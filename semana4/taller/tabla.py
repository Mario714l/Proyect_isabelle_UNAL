# tabla.py  ---  la tabla del informe: las configuraciones lado a lado
# Uso:  python3 tabla.py informe_c1.json informe_c2.json informe_c3.json
# Cada archivo es el --informe que deja evaluar.py. Deben ser del MISMO
# benchmark y del MISMO modelo; si no, la comparacion no dice nada.
import json, sys

ESTADOS = ["aceptada", "estilo", "rechazada", "trampa", "sin respuesta"]

if len(sys.argv) < 3:
    sys.exit("Uso: python3 tabla.py informe_c1.json informe_c2.json [informe_c3.json]")

informes = [{r["id"]: r["resultado"] for r in json.load(open(f, encoding="utf-8"))}
            for f in sys.argv[1:]]
nombres = [f"C{i}" for i in range(1, len(informes) + 1)]
ids = list(informes[0])
if any(set(inf) != set(ids) for inf in informes):
    sys.exit("Los informes no son del mismo benchmark: tienen preguntas distintas.")

# 1. cuantas preguntas en cada estado
print(f"{'':<16}" + "".join(f"{n:>8}" for n in nombres))
for e in ESTADOS:
    fila = [sum(1 for v in inf.values() if v == e) for inf in informes]
    if any(fila):
        print(f"{e:<16}" + "".join(f"{x:>8}" for x in fila))
print(f"{'preguntas':<16}" + "".join(f"{len(ids):>8}" for _ in nombres))

# 2. las que cambian entre una configuracion y la siguiente
for a in range(len(informes) - 1):
    b = a + 1
    gana = [i for i in ids if informes[a][i] != "aceptada" and informes[b][i] == "aceptada"]
    pierde = [i for i in ids if informes[a][i] == "aceptada" and informes[b][i] != "aceptada"]
    print(f"\nDe {nombres[a]} a {nombres[b]}: ganan {len(gana)}, pierden {len(pierde)}")
    for i in pierde:
        print(f"   pierde  {i}  ({informes[a][i]} -> {informes[b][i]})")
