# correr.py  ---  la configuracion 3 sobre CUALQUIER benchmark (no solo R1)
# Uso:  python3 correr.py bench_AB.json AB        (todas las preguntas)
#       python3 correr.py bench_AB.json AB 3      (solo las 3 primeras, para probar)
# Deja: respuestas_AB.json (para evaluar.py), veredictos_AB.json y registros/AB.jsonl
# Es config3.py de la semana 3 con dos cambios: el benchmark y la etiqueta
# entran por la linea de comandos.
import json, os, sys

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(AQUI, "..", "..", "semana3", "taller"))
from demostrar import demostrar, MAX_INTENTOS      # el mismo bucle de la semana 3
from utilidades import registrar
from buscar import cargar

if len(sys.argv) < 3:
    sys.exit("Uso: python3 correr.py benchmark.json ETIQUETA [n]")
preguntas = json.load(open(sys.argv[1], encoding="utf-8"))
etiqueta = sys.argv[2]
if len(sys.argv) > 3:
    preguntas = preguntas[:int(sys.argv[3])]

os.makedirs("registros", exist_ok=True)
indice = cargar()
respuestas, veredictos = {}, {}
for i, p in enumerate(preguntas, 1):
    r = demostrar(p, indice)
    registrar(f"registros/{etiqueta}.jsonl", **r)                 # R5
    respuestas[p["id"]] = r["prueba"]
    veredictos[p["id"]] = {"resultado": r["resultado"], "verificada": r["verificada"],
                           "intentos": len(r["intentos"]), "intento_final": r["intento_final"]}
    camino = " ".join(x["resultado"][:3].upper() for x in r["intentos"])
    print(f"[{i}/{len(preguntas)}] {p['id']:<26} {r['resultado']:<10} {camino}", flush=True)

json.dump(respuestas, open(f"respuestas_{etiqueta}.json", "w", encoding="utf-8"),
          ensure_ascii=False, indent=1)
json.dump(veredictos, open(f"veredictos_{etiqueta}.json", "w", encoding="utf-8"),
          ensure_ascii=False, indent=1)

n = len(preguntas)
print("\nAceptadas segun el numero de intentos permitidos")
for k in range(1, MAX_INTENTOS + 1):
    a = sum(1 for v in veredictos.values() if v["resultado"] == "aceptada" and v["intento_final"] <= k)
    print(f"  hasta {k} intento(s): {a:>3} de {n}   " + "#" * a)
print(f"\nListo: respuestas_{etiqueta}.json y veredictos_{etiqueta}.json")
