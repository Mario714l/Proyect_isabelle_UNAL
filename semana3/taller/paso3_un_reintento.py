# paso3_un_reintento.py  ---  una sola vuelta de la flecha roja, a mano y a la vista
# Uso:  python3 paso3_un_reintento.py 5      (el numero es el ejercicio de R1)
import json, os, sys
from demostrar import preguntar, pedir_mensajes, extraer_prueba, cargar, pasajes_para, extra_para_demostrar
from revisar import revisar, correccion

AQUI = os.path.dirname(os.path.abspath(__file__))
preguntas = json.load(open(os.path.join(AQUI, "..", "..", "Recursos", "benchmark_R1.json"), encoding="utf-8"))
p = preguntas[int(sys.argv[1]) - 1 if len(sys.argv) > 1 else 4]
print(p["enunciado"])

# 1. lo mismo de la semana 2: buscar y preguntar
base = pedir_mensajes(p, extra=extra_para_demostrar(pasajes_para(p, cargar(), 3)))
prueba1 = extraer_prueba(preguntar(base))
v1 = revisar(p, prueba1)
print("\n=== Intento 1:", v1["resultado"].upper(), "===\n" + (prueba1 or "(sin demostracion)"))
if v1["resultado"] == "aceptada":
    sys.exit("\nIsabelle la acepto al primer intento: no hay nada que corregir. Prueben otro ejercicio.")

# 2. la flecha roja: el motivo vuelve al modelo
aviso = correccion(p, prueba1, v1)
print("\n=== Lo que se le devuelve al modelo ===\n" + aviso)

# 3. el modelo recibe: la pregunta original + su intento + la correccion
msgs = base + [{"role": "assistant", "content": prueba1 or "(sin demostracion)"},
               {"role": "user",      "content": aviso}]
prueba2 = extraer_prueba(preguntar(msgs))
v2 = revisar(p, prueba2)
print("\n=== Intento 2:", v2["resultado"].upper(), "===\n" + (prueba2 or "(sin demostracion)"))
if v2.get("detalle"):
    print("\nIsabelle:", v2["detalle"])
if prueba2 == prueba1:
    print("\nOjo: el modelo repitio exactamente la misma demostracion.")
