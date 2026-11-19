# paso2_correccion.py  ---  el mensaje que recibiria el modelo despues de un rechazo
# Uso:  python3 paso2_correccion.py
import json, os
from revisar import revisar, correccion

AQUI = os.path.dirname(os.path.abspath(__file__))
p = json.load(open(os.path.join(AQUI, "..", "..", "Recursos", "benchmark_R1.json"), encoding="utf-8"))[0]
mala = 'proof -\n  show "q" using 2 1 by (rule mp)\nqed'

v = revisar(p, mala)
antes = (p["contexto"] + p["enunciado"] + "\n").count("\n")
print(f"La teoria que ve Isabelle tiene {antes} lineas antes de la demostracion.\n")
print("=== Lo que dice Isabelle ===")
print(v["detalle"])
print("\n=== Lo que se le devuelve al modelo ===")
print(correccion(p, mala, v))
