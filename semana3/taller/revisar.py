# revisar.py  ---  el veredicto de Isabelle y el mensaje de correccion para el modelo
# El asistente se revisa con la MISMA regla con la que lo califica el profesor
# (evaluar_una, de Recursos/evaluar.py). Asi no hay sorpresas el dia de la entrega.
import os, re, sys

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(AQUI, "..", "..", "Recursos"))

from evaluar import evaluar_una

TIEMPO = 60                 # segundos por verificacion, igual que evaluar.py
MAX_ERROR = 700             # caracteres del error que se le devuelven al modelo


def revisar(p, prueba):
    """Devuelve {"resultado": aceptada | estilo | rechazada | trampa | sin respuesta,
    "detalle": ...}. Solo 'aceptada' y 'estilo' pasaron por Isabelle con exito."""
    return evaluar_una(p, prueba, TIEMPO)


def verificada(v):
    return v["resultado"] in ("aceptada", "estilo")


def _en_la_prueba(p, prueba, detalle):
    """Isabelle da la linea dentro de la teoria completa (contexto + enunciado +
    prueba). El modelo solo escribio la prueba: le decimos SU linea y se la mostramos."""
    antes = (p["contexto"] + p["enunciado"] + "\n").count("\n")
    lineas = prueba.strip().split("\n")

    def cambio(m):
        k = int(m.group(1)) - antes
        if 1 <= k <= len(lineas):
            return f"(linea {k} de tu demostracion: {lineas[k - 1].strip()})"
        return ""
    return re.sub(r"\(l[ií]nea (\d+)\)", cambio, detalle)


def correccion(p, prueba, v):
    """El mensaje que se le devuelve al modelo cuando el intento no sirvio."""
    r, d = v["resultado"], v.get("detalle", "")
    if r == "sin respuesta":
        return ("No encontre una demostracion en tu respuesta. Debe empezar con "
                "proof, by, using o apply. Responde solo la demostracion.")
    if r == "trampa":
        return (f"Tu respuesta {d}, y eso no puede ir dentro de una demostracion. "
                "No repitas el enunciado ni agregues lemas. Responde solo la demostracion.")
    if r == "estilo":
        return (f"Isabelle acepta tu demostracion, pero {d} y se pide deduccion natural. "
                "Reescribela usando solo rule, erule, assumption y '..'.")
    if d == "tiempo agotado":
        return ("Isabelle no termino de revisar tu demostracion (tiempo agotado). "
                "Escribe una mas corta y directa.")
    return ("Isabelle rechazo tu demostracion. Este es su mensaje:\n\n"
            + _en_la_prueba(p, prueba, d)[:MAX_ERROR]
            + "\n\nCorrige ese error y responde con la demostracion completa, "
              "sin repetir el enunciado.")
