# errores.py  ---  el analisis de errores: que le dijo Isabelle al modelo y que hizo el modelo
# Uso:  python3 errores.py ../../semana3/taller/registros/config3.jsonl
#       python3 errores.py registros/AB.jsonl 5     (y muestra 5 ejemplos de cada tipo)
# Lee los registros (R5): un intento por linea de la tabla, con el mensaje de Isabelle.
import json, re, sys
from collections import Counter
from difflib import SequenceMatcher

# El tipo de error sale de la primera frase del mensaje de Isabelle.
# El orden importa: se usa la primera que coincide.
TIPOS = [
    ("tiempo agotado",        r"tiempo agotado"),
    ("sintaxis o simbolos",   r"Inner lexical error|Inner syntax error|Outer syntax error|Malformed command syntax|Bad (input|token)"),
    ("hecho inexistente",     r"Undefined fact"),
    ("metodo inexistente",    r"Undefined method|Undefined attribute"),
    ("tipos",                 r"Type unification failed"),
    ("la regla no aplica",    r"Failed to apply initial proof method"),
    ("no cierra la meta",     r"Failed to finish proof|Failed to apply terminal proof method|Failed to refine any pending goal"),
    ("estructura de Isar",    r"Illegal application of proof command|Bad context for command|proof command"),
]


def tipo_de(intento):
    r = intento["resultado"]
    if r != "rechazada":
        return r                                    # aceptada, estilo, trampa, sin respuesta
    for nombre, patron in TIPOS:
        if re.search(patron, intento.get("detalle") or ""):
            return nombre
    return "otro"


def parecido(a, b):
    return SequenceMatcher(None, a or "", b or "").ratio()


def reaccion(antes, despues):
    """Que hizo el modelo con la correccion: compara dos intentos seguidos."""
    if despues.get("repetida") or (despues["prueba"] or "") == (antes["prueba"] or ""):
        return "repitio lo mismo"
    if parecido(antes["prueba"], despues["prueba"]) >= 0.8:
        return "cambio poco"
    return "cambio mucho"


if len(sys.argv) < 2:
    sys.exit("Uso: python3 errores.py registros/config3.jsonl [ejemplos]")
EJEMPLOS = int(sys.argv[2]) if len(sys.argv) > 2 else 0
registros = [json.loads(l) for l in open(sys.argv[1], encoding="utf-8") if l.strip()]

tipos, reacciones, rescates, ejemplos = Counter(), Counter(), Counter(), {}
for reg in registros:
    ints = reg["intentos"]
    for x in ints:
        t = tipo_de(x)
        tipos[t] += 1
        if t not in ("aceptada", "estilo") and len(ejemplos.setdefault(t, [])) < EJEMPLOS:
            ejemplos[t].append((reg["id"], x["n"], x["prueba"], x.get("detalle", "")))
    for a, b in zip(ints, ints[1:]):
        reacciones[reaccion(a, b)] += 1
    if ints and ints[0]["resultado"] != "aceptada":
        rescates["aceptada despues de corregir" if reg["resultado"] == "aceptada"
                 else "nunca aceptada"] += 1
    else:
        rescates["aceptada al primer intento"] += 1

n = sum(tipos.values())
print(f"{len(registros)} preguntas, {n} intentos\n")
print("Resultado de cada intento")
for t, c in tipos.most_common():
    print(f"  {t:<22} {c:>4}  ({100 * c / n:.0f}%)")

m = sum(reacciones.values())
print(f"\nQue hizo el modelo despues de una correccion ({m} reintentos)")
for t, c in reacciones.most_common():
    print(f"  {t:<22} {c:>4}  ({100 * c / m:.0f}%)")

print("\nPor pregunta")
for t, c in rescates.most_common():
    print(f"  {t:<30} {c:>4}")

for t, lista in ejemplos.items():
    print(f"\n=== {t} ===")
    for pid, k, prueba, detalle in lista:
        print(f"--- {pid}, intento {k}")
        print((prueba or "(sin demostracion)").strip()[:400])
        if detalle:
            print("   Isabelle: " + detalle.strip().split("\n")[0][:200])
