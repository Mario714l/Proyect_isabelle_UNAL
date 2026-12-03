# config3.py  ---  configuracion 3: recuperacion + verificacion con Isabelle + correccion
# Uso:  python3 config3.py        (las 58)
#       python3 config3.py 3      (solo las 3 primeras, para probar)
# Antes:  python3 ../../semana2/taller/indexar.py   (si no existe indice.json)
import json, os, sys

AQUI = os.path.dirname(os.path.abspath(__file__))
from demostrar_control import demostrar, MAX_INTENTOS      # tambien deja listas las rutas
from utilidades import registrar
from buscar import cargar

BENCH = os.path.join(AQUI, "..", "..", "Recursos", "benchmark_R1.json")
os.makedirs("registros", exist_ok=True)

indice = cargar()
preguntas = json.load(open(BENCH, encoding="utf-8"))
if len(sys.argv) > 1:
    preguntas = preguntas[:int(sys.argv[1])]

respuestas, veredictos = {}, {}
for i, p in enumerate(preguntas, 1):
    r = demostrar(p, indice)
    registrar("registros/control.jsonl", **r)            # R5: cada intento y cada veredicto
    respuestas[p["id"]] = r["prueba"]
    veredictos[p["id"]] = {"resultado": r["resultado"], "verificada": r["verificada"],
                           "intentos": len(r["intentos"]), "intento_final": r["intento_final"]}
    camino = " ".join(x["resultado"][:3].upper() for x in r["intentos"])
    print(f"[{i}/{len(preguntas)}] {p['id']:<18} {r['resultado']:<10} {camino}", flush=True)

json.dump(respuestas, open("respuestas_control.json", "w", encoding="utf-8"),
          ensure_ascii=False, indent=1)
json.dump(veredictos, open("veredictos_control.json", "w", encoding="utf-8"),
          ensure_ascii=False, indent=1)

# La curva de la semana: cuantas quedan aceptadas si solo se permiten 1, 2, ... intentos
n = len(preguntas)
print("\nAceptadas segun el numero de intentos permitidos")
for k in range(1, MAX_INTENTOS + 1):
    a = sum(1 for v in veredictos.values() if v["resultado"] == "aceptada" and v["intento_final"] <= k)
    print(f"  hasta {k} intento(s): {a:>3} de {n}   " + "#" * a)
print("\nListo: respuestas_config3.json (para evaluar.py) y veredictos_config3.json")
