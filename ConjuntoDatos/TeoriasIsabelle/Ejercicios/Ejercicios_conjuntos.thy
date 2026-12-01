(* Conjuntos --- ejercicios.
   Basados en la teoría vista en clase isabelle/conjuntos.thy.
   Dificultad: [*] básico, [**] medio, [***] avanzado. *)

theory Ejercicios_conjuntos
  imports Main
begin

chapter \<open>Conjuntos --- ejercicios\<close>

text \<open>
  Instrucciones:
  \<^item> Sustituya cada \<open>oops\<close> por una demostración.
  \<^item> Antes de demostrar, pruebe el enunciado con \<open>quickcheck\<close>.
  \<^item> Donde se pida \<^bold>\<open>demostración detallada\<close>, cada paso debe usar una sola
    regla con nombre, \<open>by (rule ...)\<close>, como en las demostraciones
    detalladas de clase. Las reglas están enunciadas en
    \<open>conjuntos.thy\<close>; para ver una, escriba \<open>thm\<close> y su nombre.
  \<^item> Donde no se pida, puede usar \<open>simp\<close>, \<open>auto\<close> o \<open>blast\<close>.
  \<^item> Puede usar, en cualquier ejercicio, los lemas de ejercicios
    anteriores.
\<close>

section \<open>Definiciones vistas en clase\<close>

text \<open>Son las mismas de la teoría de clase. No las modifique.\<close>

definition Pares :: "nat set" where
  "Pares \<equiv> {n. \<exists>m. n = 2*m}"

definition Impares :: "nat set" where
  "Impares \<equiv> {n. \<exists>m. n = 2*m + 1}"

definition sumaConj :: "nat set \<Rightarrow> nat" where
  "sumaConj S \<equiv> \<Sum>S"

definition mi_imagen :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a set \<Rightarrow> 'b set" where
  "mi_imagen f A = Finite_Set.fold (\<lambda>x B. insert (f x) B) {} A"

interpretation mi_imagen_conm: comp_fun_commute "\<lambda>x B. insert (f x) B"
  by unfold_locales auto

lemma mi_imagen_es_imagen: "finite A \<Longrightarrow> mi_imagen f A = f ` A"
  by (induct rule: finite_induct) (simp_all add: mi_imagen_def)


section \<open>Parte A --- Álgebra de conjuntos con reglas\<close>

text \<open>
  Reglas que se usan en esta parte (además de \<open>notI\<close> y \<open>notE\<close>):
  \<^item> inclusión e igualdad: \<open>subsetI\<close>, \<open>subsetD\<close>, \<open>equalityI\<close>,
    \<open>empty_subsetI\<close>;
  \<^item> intersección: \<open>IntI\<close>, \<open>IntD1\<close>, \<open>IntD2\<close>;
  \<^item> unión: \<open>UnI1\<close>, \<open>UnI2\<close>, \<open>UnE\<close>;
  \<^item> complementario: \<open>ComplI\<close>, \<open>ComplD\<close>;
  \<^item> diferencia: \<open>DiffI\<close>, \<open>DiffD1\<close>, \<open>DiffD2\<close>.
\<close>

text \<open>
  Ejercicio A1 [*]. Demostración detallada.
\<close>
lemma ejercicio_A1: "A \<inter> B \<subseteq> A \<union> B"
  oops

text \<open>
  Ejercicio A2 [*]. La intersección es conmutativa. Demostración
  detallada, con \<open>equalityI\<close>.
\<close>
lemma ejercicio_A2: "A \<inter> B = B \<inter> A"
  oops

text \<open>
  Ejercicio A3 [**]. La unión distribuye sobre la intersección.
  Demostración detallada. En la segunda inclusión hacen falta dos
  \<open>UnE\<close>, uno dentro de otro.
\<close>
lemma ejercicio_A3: "A \<union> (B \<inter> C) = (A \<union> B) \<inter> (A \<union> C)"
  oops

text \<open>
  Ejercicio A4 [**]. Ley de De Morgan para conjuntos (en la biblioteca
  es \<open>Compl_Un\<close>; aquí no se puede usar). Demostración detallada.
\<close>
lemma ejercicio_A4: "- (A \<union> B) = - A \<inter> - B"
  oops

text \<open>
  Ejercicio A5 [*]. El complementario invierte la inclusión.
  Demostración detallada.
\<close>
lemma ejercicio_A5: "A \<subseteq> B \<Longrightarrow> - B \<subseteq> - A"
  oops

text \<open>
  Ejercicio A6 [**]. Es el análogo, para la unión, del lema de clase
  \<open>A \<subseteq> B \<longleftrightarrow> A \<inter> B = A\<close>. Demostración detallada; en la vuelta
  puede usar \<open>subst\<close> con la hipótesis, como en clase.
\<close>
lemma ejercicio_A6: "A \<subseteq> B \<longleftrightarrow> A \<union> B = B"
  oops

text \<open>
  Ejercicio A7 [**]. \<questiondown>Es asociativa la diferencia? Compruébelo con
  \<open>quickcheck\<close> y escriba, en un \<open>text\<close>, el contraejemplo.
\<close>
lemma "A - (B - C) = (A - B) - C"
  oops

text \<open>
  Lo que sí es cierto: quitar \<open>B \<union> C\<close> es quitar \<open>B\<close> y después
  \<open>C\<close>. Demostración detallada, con las reglas de la diferencia.
\<close>
lemma ejercicio_A7: "A - (B \<union> C) = (A - B) - C"
  oops

text \<open>
  Ejercicio A8 [*]. Demuéstrelo primero con \<open>blast\<close>. Opcional: hágalo
  también detallado.
\<close>
lemma ejercicio_A8: "A \<inter> (B - C) = (A \<inter> B) - C"
  oops

text \<open>
  Ejercicio A9 [**]. Si \<open>A \<subseteq> B\<close>, ningún elemento de \<open>A\<close> está fuera de
  \<open>B\<close>. Demostración detallada. Para concluir \<open>x \<in> {}\<close> a partir de
  \<open>False\<close> use \<open>FalseE\<close>; para \<open>{} \<subseteq> X\<close>, \<open>empty_subsetI\<close>.
\<close>
lemma ejercicio_A9: "A \<subseteq> B \<Longrightarrow> A \<inter> - B = {}"
  oops


section \<open>Parte B --- Comprensión y cuantificadores acotados\<close>

text \<open>
  Ejercicio B1 [**]. Todo natural es par o impar (con las definiciones
  \<open>Pares\<close> e \<open>Impares\<close> de clase). Primero B1a, por inducción sobre
  \<open>n\<close>: en el paso, distinga con \<open>UnE\<close> si \<open>n\<close> es par o impar, y
  saque el testigo con \<open>obtain\<close>. Luego B1, sin inducción.
\<close>
lemma ejercicio_B1a: "n \<in> Pares \<union> Impares"
  oops

lemma ejercicio_B1: "Pares \<union> Impares = UNIV"
  oops

text \<open>
  Ejercicio B2 [*]. Comprensión e intersección.
\<close>
lemma ejercicio_B2: "{x. P x \<and> Q x} = {x. P x} \<inter> {x. Q x}"
  oops

text \<open>
  Ejercicio B3 [**]. Un cuantificador universal acotado a una unión.
  Demostración detallada, con \<open>ballI\<close> y \<open>bspec\<close>.
\<close>
lemma ejercicio_B3: "(\<forall>x\<in>A \<union> B. P x) \<longleftrightarrow> (\<forall>x\<in>A. P x) \<and> (\<forall>x\<in>B. P x)"
  oops

text \<open>
  Ejercicio B4 [**]. Lo mismo para el existencial. Demostración
  detallada, con \<open>bexI\<close> y \<open>bexE\<close>.
\<close>
lemma ejercicio_B4: "(\<exists>x\<in>A \<union> B. P x) \<longleftrightarrow> (\<exists>x\<in>A. P x) \<or> (\<exists>x\<in>B. P x)"
  oops

text \<open>
  Ejercicio B5 [**]. Una unión indexada está contenida en \<open>C\<close> si y solo
  si lo está cada uno de sus conjuntos.
\<close>
lemma ejercicio_B5: "(\<Union>x\<in>A. B x) \<subseteq> C \<longleftrightarrow> (\<forall>x\<in>A. B x \<subseteq> C)"
  oops

text \<open>
  Ejercicio B6 [*]. El conjunto potencia distribuye sobre la
  intersección.
\<close>
lemma ejercicio_B6: "Pow (A \<inter> B) = Pow A \<inter> Pow B"
  oops

text \<open>
  Ejercicio B7 [**]. \<questiondown>Y sobre la unión? Compruébelo con \<open>quickcheck\<close>
  y explique el contraejemplo en un \<open>text\<close>.
\<close>
lemma "Pow (A \<union> B) = Pow A \<union> Pow B"
  oops

text \<open>Lo que sí es cierto:\<close>
lemma ejercicio_B7: "Pow A \<union> Pow B \<subseteq> Pow (A \<union> B)"
  oops


section \<open>Parte C --- Conjuntos finitos, sumas e inducción\<close>

text \<open>
  Ejercicio C1 [*]. Sin inducción, con el lema \<open>card_Un_Int\<close> de clase.
\<close>
lemma ejercicio_C1:
  assumes "finite A" and "finite B"
  shows "card (A \<union> B) \<le> card A + card B"
  oops

text \<open>
  Ejercicio C2 [**]. Una constante sale de la suma. Inducción sobre
  conjuntos finitos (\<open>finite_induct\<close>), con la cadena de igualdades
  en el paso, como en el Ejemplo 2 de clase.
\<close>
lemma ejercicio_C2:
  assumes "finite A"
  shows "(\<Sum>x\<in>A. c * f x) = c * (\<Sum>x\<in>A. (f x :: nat))"
  oops

text \<open>
  Ejercicio C3 [**]. La suma es monótona. La premisa sobre \<open>f\<close> y
  \<open>g\<close> participa en la inducción, como en el Ejemplo 3 de clase
  (\<open>insert.prems\<close>).
\<close>
lemma ejercicio_C3:
  assumes "finite A"
      and "\<forall>x\<in>A. f x \<le> g x"
  shows "(\<Sum>x\<in>A. f x) \<le> (\<Sum>x\<in>A. (g x :: nat))"
  oops

text \<open>
  Ejercicio C4 [*]. Sin inducción, con C2.
\<close>
lemma ejercicio_C4:
  assumes "finite A"
  shows "even (\<Sum>x\<in>A. 2 * (f x :: nat))"
  oops

text \<open>
  Ejercicio C5 [**]. Si \<open>0\<close> no está en \<open>A\<close>, cada elemento aporta al
  menos 1 a la suma.
\<close>
lemma ejercicio_C5:
  assumes "finite A"
      and "0 \<notin> A"
  shows "card A \<le> \<Sum>(A :: nat set)"
  oops

text \<open>
  Ejercicio C6 [**]. Todo conjunto finito no vacío de naturales tiene
  mínimo. Adapte la demostración de \<open>existe_maximo\<close> de clase.
\<close>
lemma ejercicio_C6:
  assumes "finite A"
      and "A \<noteq> {}"
  shows "\<exists>m\<in>A. \<forall>x\<in>A. (m :: nat) \<le> x"
  oops

text \<open>
  Ejercicio C7 [**]. Este resultado ya está en la biblioteca. Búsquelo
  con \<open>find_theorems\<close>, por ejemplo
    \<open>find_theorems "sum _ (_ \<union> _)"\<close>,
  y úselo, sin inducción.
\<close>
lemma ejercicio_C7:
  assumes "finite A" and "finite B"
  shows "sumaConj (A \<union> B) + sumaConj (A \<inter> B) = sumaConj A + sumaConj B"
  oops

text \<open>
  Ejercicio C8 [***]. La suma de Gauss, ahora con \<open>\<Sum>\<close> sobre el
  intervalo \<open>{0..n}\<close>. Inducción sobre \<open>n\<close>; en el paso, el lema
  \<open>sum.atLeast0_atMost_Suc\<close> separa el último sumando.
\<close>
lemma ejercicio_C8: "2 * (\<Sum>i\<in>{0..n}. i) = n * (n + 1 :: nat)"
  oops

text \<open>
  Ejercicio C9 [*]. La imagen construida con \<open>fold\<close> no tiene más
  elementos que el conjunto. Sin inducción: use \<open>mi_imagen_es_imagen\<close>
  y el lema de la biblioteca \<open>card_image_le\<close>.
\<close>
lemma ejercicio_C9: "finite A \<Longrightarrow> card (mi_imagen f A) \<le> card A"
  oops


section \<open>Parte D --- Relaciones\<close>

text \<open>
  Reglas de la clausura reflexiva y transitiva \<open>r\<^sup>*\<close>:
  \<open>rtrancl_refl\<close>, \<open>r_into_rtrancl\<close>, \<open>rtrancl_trans\<close> y, para la
  inducción, \<open>rtrancl_induct\<close>.
\<close>

text \<open>
  Ejercicio D1 [*]. Dos pasos de \<open>r\<close> son un camino de \<open>r\<^sup>*\<close>.
  Demostración detallada.
\<close>
lemma ejercicio_D1: "\<lbrakk>(x,y) \<in> r; (y,z) \<in> r\<rbrakk> \<Longrightarrow> (x,z) \<in> r\<^sup>*"
  oops

text \<open>
  Ejercicio D2 [***]. La clausura es monótona. Demostración detallada,
  por \<open>rtrancl_induct\<close>, como \<open>rtrancl_converseD\<close> en clase.
\<close>
lemma ejercicio_D2:
  assumes rs: "r \<subseteq> s"
      and "(x,y) \<in> r\<^sup>*"
  shows "(x,y) \<in> s\<^sup>*"
  oops

text \<open>
  Ejercicio D3 [**]. La clausura reflexiva contiene la identidad.
  Sugerencia: los elementos de \<open>Id\<close> son pares; saque el par con
  \<open>IdE\<close>.
\<close>
lemma ejercicio_D3: "Id \<subseteq> r\<^sup>*"
  oops

end
