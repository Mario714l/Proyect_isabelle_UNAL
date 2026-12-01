theory conjuntos
 imports Main
 HOL.Set
 HOL.Finite_Set
 HOL.Fun
begin

text \<open>
Nota. Las teorías elementales de conjuntos son:
-  HOL/Set.thy. 
-  HOL.Finite_Set
\<close>

section \<open> Conjuntos \<close>
subsection \<open> Operaciones con conjuntos \<close>

text \<open>
Nota. En un conjunto todos los elemento son del mismo tipo
(por ejemplo, del tipo \<tau>) y el conjunto tiene tipo (en el ejemplo, "\<tau> set").
\<close>

text \<open>
Reglas de la intersección:
\<sqdot> IntI: \<lbrakk>c \<in> A; c \<in> B\<rbrakk> =\<Rightarrow> c \<in> A \<inter> B
\<sqdot> IntD1: c \<in> A \<inter> B =\<Rightarrow> c \<in> A
\<sqdot> IntD2: c \<in> A \<inter> B =\<Rightarrow> c \<in> B

Las reglas de la unión:

\<sqdot> UnI1: c \<in> A \<Longrightarrow> c \<in> A \<union> B
\<sqdot> UnI2: c \<in> B \<Longrightarrow> c \<in> A \<union> B
\<sqdot> UnE:  \<lbrakk>c \<in> A \<union> B; c \<in> A \<Longrightarrow> P; c \<in> B \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P

Nota. Propiedades del complementario:
\<sqdot> Compl_iff: (c \<in> - A) = (c \<notin> A)
\<sqdot> Compl_Un: - (A \<union> B) = - A \<inter> - B

Nota. El conjunto vacío se representa por {} y el universal por UNIV.

Nota. Propiedades de la diferencia y del complementario:
\<sqdot> Diff_disjoint: A \<inter> (B - A) = {}
\<sqdot> Compl_partition: A \<union> - A = UNIV

Nota. Reglas de la relación de subconjunto:
\<sqdot> subsetI: (\<and>x. x \<in> A =\<Rightarrow> x \<in> B) =\<Rightarrow> A \<subseteq> B
\<sqdot> subsetD: \<lbrakk>A \<subseteq> B; c \<in> A\<rbrakk> =\<Rightarrow> c \<in> B
.\<close>

lemma "(x \<in> A \<inter> B) = (x \<in> A \<and> x \<in> B)"
by simp

lemma "(x \<in> A \<inter> B)\<longleftrightarrow>(x \<in> A \<and> x \<in> B)"
by simp

lemma "(x \<in> A \<inter> B) \<equiv> (x \<in> A \<and> x \<in> B)"
by simp

lemma "(x \<in> A \<union> B) = (x \<in> A \<or> x \<in> B)"
  by simp

lemma "(A \<subseteq> B) = (\<forall> x. x \<in> A \<longrightarrow> x \<in> B)"
  by auto

lemma "(A \<union> B \<subseteq> C) = (A \<subseteq> C \<and> B \<subseteq> C)"
by simp

lemma "(A \<union> B \<subseteq> C) \<equiv> (A \<subseteq> C \<and> B \<subseteq> C)"
by simp

lemma "(A \<union> B \<subseteq> C) \<longleftrightarrow> (A \<subseteq> C \<and> B \<subseteq> C)"
by simp

text \<open>
Demostración detallada, con las reglas de la inclusión (subsetI, subsetD) y de la unión (UnI1, UnI2, UnE):
\<close>

lemma "(A \<union> B \<subseteq> C) \<longleftrightarrow> (A \<subseteq> C \<and> B \<subseteq> C)"
proof (rule iffI)
  assume h: "A \<union> B \<subseteq> C"
  show "A \<subseteq> C \<and> B \<subseteq> C"
  proof (rule conjI)
    show "A \<subseteq> C"
    proof (rule subsetI)
      fix x
      assume "x \<in> A"
      then have "x \<in> A \<union> B" by (rule UnI1)
      with h show "x \<in> C" by (rule subsetD)
    qed
  next
    show "B \<subseteq> C"
    proof (rule subsetI)
      fix x
      assume "x \<in> B"
      then have "x \<in> A \<union> B" by (rule UnI2)
      with h show "x \<in> C" by (rule subsetD)
    qed
  qed
next
  assume h: "A \<subseteq> C \<and> B \<subseteq> C"
  then have hA: "A \<subseteq> C" by (rule conjunct1)
  from h have hB: "B \<subseteq> C" by (rule conjunct2)
  show "A \<union> B \<subseteq> C"
  proof (rule subsetI)
    fix x
    assume "x \<in> A \<union> B"
    then show "x \<in> C"
    proof (rule UnE)
      assume "x \<in> A"
      with hA show "x \<in> C" by (rule subsetD)
    next
      assume "x \<in> B"
      with hB show "x \<in> C" by (rule subsetD)
    qed
  qed
qed

text \<open>Otra forma de hacer la demostración sin hacer explícitas  las reglas.\<close>

lemma "(A \<union> B \<subseteq> C) \<longleftrightarrow> (A \<subseteq> C \<and> B \<subseteq> C)"
proof
  assume hip:  "A \<union> B \<subseteq> C"
  show  "A \<subseteq> C \<and> B \<subseteq> C"
  proof-
    {fix x
     assume "x \<in> A" 
     hence "x \<in> A \<or> x \<in> B" by auto
     hence  "x \<in> A \<union> B" by auto
     hence "x \<in> C" using hip by auto}
   hence "A \<subseteq> C" by auto
   moreover
   {fix x
      assume "x \<in> B" 
      hence "x \<in> A \<or> x \<in> B" by auto
      hence  "x \<in> A \<union> B" by auto
      hence"x \<in> C" using hip by auto}
    hence "B \<subseteq> C" by auto
    ultimately
    show ?thesis by auto
  qed
next
  assume hip: "A \<subseteq> C \<and> B \<subseteq> C"
  {fix x
     assume "x \<in> A" hence  "x \<in> C" using hip by auto}
    moreover
  {fix x
    assume "x \<in> B" hence  "x \<in> C" using hip by auto}
  ultimately
  show "A \<union> B \<subseteq> C" by auto
qed

text \<open>
Nota. Propiedades del complementario:
\<sqdot> Compl_iff: (c \<in> - A) = (c \<notin> A)
\<sqdot> Compl_Un: - (A \<union> B) = - A \<inter> - B
\<close>

lemma "(A \<subseteq> -B) = (B \<subseteq> -A)"
proof
  {assume hip: "A \<subseteq> - B"
    {fix x
    assume hip1: "x \<in> B"
     have "x \<notin> A" 
    proof-
      {assume "x \<in> A"
      hence  "x \<notin> B" using hip by auto 
      hence  False using hip1 by auto
      hence  "x \<notin> A" by auto}
    thus ?thesis by auto
  qed}
  thus "B \<subseteq> -A" by auto
next
assume hip: "B \<subseteq> - A"
    {fix x
    assume hip1: "x \<in> A"
     have "x \<notin> B" 
    proof-
      {assume "x \<in> B"
      hence  "x \<notin> A" using hip by auto 
      hence  False using hip1 by auto
      hence  "x \<notin> B" by auto}
    thus ?thesis by auto
  qed}
  thus "A \<subseteq> -B" by auto}
qed

text \<open>
Demostración detallada, nombrando la regla de cada paso. Usa, además
de subsetI y subsetD, las reglas del complementario:
\<sqdot> ComplI: (c \<in> A \<Longrightarrow> False) \<Longrightarrow> c \<in> - A
\<sqdot> ComplD: c \<in> - A \<Longrightarrow> c \<notin> A
\<close>

lemma "(A \<subseteq> -B) = (B \<subseteq> -A)"
proof (rule iffI)
  assume h: "A \<subseteq> -B"
  show "B \<subseteq> -A"
  proof (rule subsetI)
    fix x
    assume hB: "x \<in> B"
    show "x \<in> -A"
    proof (rule ComplI)
      assume hA: "x \<in> A"
      with h have "x \<in> -B" by (rule subsetD)
      then have "x \<notin> B" by (rule ComplD)
      then show False using hB by (rule notE)
    qed
  qed
next
  assume h: "B \<subseteq> -A"
  show "A \<subseteq> -B"
  proof (rule subsetI)
    fix x
    assume hA: "x \<in> A"
    show "x \<in> -B"
    proof (rule ComplI)
      assume hB: "x \<in> B"
      with h have "x \<in> -A" by (rule subsetD)
      then have "x \<notin> A" by (rule ComplD)
      then show False using hA by (rule notE)
    qed
  qed
qed

lemma "(A \<subseteq> -B) = (B \<subseteq> -A)"
by blast

text \<open>
Principio de extensionalidad de conjuntos:

                       \<sqdot> set_ext: (\<and>x. (x \<in> A) = (x \<in> B)) =\<Rightarrow> A = B

Reglas de la igualdad de conjuntos:
\<sqdot> equalityI: \<lbrakk>A \<subseteq> B; B \<subseteq> A\<rbrakk> =\<Rightarrow> A = B
\<sqdot> equalityE: \<lbrakk>A = B; \<lbrakk>A \<subseteq> B; B \<subseteq> A\<rbrakk> =\<Rightarrow> P\<rbrakk> =\<Rightarrow> P
\<close>

lemma "A\<subseteq>B \<longleftrightarrow> A \<inter> B = A"
proof
  assume hip: "A\<subseteq>B"
  {fix x 
    assume "x \<in> A \<inter> B"
    hence "x \<in> A" by auto}
  moreover
   {fix x 
     assume hip1: "x \<in> A"
     hence "x \<in> B" using hip by auto
     hence "x\<in>A \<and> x\<in>B" using hip1 by auto}
   ultimately
   show "A \<inter> B = A" by auto
 next
   assume hip1: "A \<inter> B = A"
   {fix x
     assume "x\<in>A"
     hence "x \<in> A \<inter> B" using hip1 by auto
     hence "x \<in> B"  by auto
   }
  thus  "A \<subseteq> B" by auto
qed

text \<open>
Demostración detallada, nombrando la regla de cada paso. Para la
igualdad de conjuntos se usa equalityI; en la vuelta, subst reescribe
con la hipótesis A \<inter> B = A.
\<close>

lemma "A\<subseteq>B \<longleftrightarrow> A \<inter> B = A"
proof (rule iffI)
  assume h: "A \<subseteq> B"
  show "A \<inter> B = A"
  proof (rule equalityI)
    show "A \<inter> B \<subseteq> A"
    proof (rule subsetI)
      fix x
      assume "x \<in> A \<inter> B"
      then show "x \<in> A" by (rule IntD1)
    qed
  next
    show "A \<subseteq> A \<inter> B"
    proof (rule subsetI)
      fix x
      assume hA: "x \<in> A"
      with h have hB: "x \<in> B" by (rule subsetD)
      from hA hB show "x \<in> A \<inter> B" by (rule IntI)
    qed
  qed
next
  assume h: "A \<inter> B = A"
  show "A \<subseteq> B"
  proof (rule subsetI)
    fix x
    assume "x \<in> A"
    then have "x \<in> A \<inter> B" by (subst h)
    then show "x \<in> B" by (rule IntD2)
  qed
qed

subsection \<open>Notación de conjuntos finitos \<close>

text \<open>
Nota. La teoría de conjuntos finitos es HOL/Finite_Set.thy.

Nota. Los conjuntos finitos se definen por inducción a partir de las
siguientes reglas inductivas:

\<sqdot> El conjunto vacío es un conjunto finito.
\<sqdot> emptyI: "finite {}"

\<sqdot> Si se le añade un elemento a un conjunto finito se obtiene otro
conjunto finito.
\<sqdot> insertI: "finite A =\<Rightarrow> finite (insert a A)"

A continuación se muestran ejemplos de conjuntos finitos.
\<close>

lemma
"insert 2 {} = {2} \<and>
insert 3 {2} = {2,3} \<and>
insert 2 {2,3} = {2,3} \<and>
{2,3} = {3,2,3,2,2}"
  by auto

text \<open>
Nota. Los conjuntos finitos se representan con la notación conjuntista
habitual: los elementos entre llaves y separados por comas.
\<close>

lemma "{a,b} \<union> {c,d} = {a,b,c,d}"
by blast

text \<open>
Nota. Conjetura falsa.
\<close>
lemma "{a,b} \<inter> {b,c} = {b}"
oops
text \<open>
Nota. Conjetura corregida.
\<close>
lemma "{a,b} \<inter> {b,c} = (if a=c then {a,b} else {b})"
  by auto

text \<open>
                    SUMAS FINITAS
\<sqdot>  sum :: "(nat \<Rightarrow> nat) \<Rightarrow> nat set \<Rightarrow> nat"
\<sqdot> (sum f A) es la suma de la aplicación de f a los elementos del conjunto finito A.
\<close>

value "sum (\<lambda>x. x^2) {1::nat,2,3}"

text \<open> Notación:
(sum f A) se denota por:  \<Sum>x\<in>A. f x
\<close>
value "\<Sum>x\<in>{1::nat,2, 3}.  x^2"
value "\<Sum>x\<in>{1::nat,2, 3}.  1::nat"

text \<open>
La suma de los elementos del conjunto finito  A se denota por:  \<Sum>A  y corresponde (sum id A)
\<close>
definition sumaConj :: "nat set \<Rightarrow> nat" where
"sumaConj S \<equiv> \<Sum>S"

value "sumaConj {1::nat,2, 3}"

text \<open>                    PRODUCTOS FINITOS
\<sqdot>  prod  :: "(nat \<Rightarrow> nat) \<Rightarrow> nat set \<Rightarrow> nat"
\<sqdot> (prod f A) es producto de la aplicación de f a los elementos del
conjunto finito A,
\<close>

value "prod (\<lambda>x. x^2) {1::nat,2,3}"

text \<open> Notación:
(prod  f A) se denota por:  \<Prod> x\<in>A. f x
\<close>

value "\<Prod>x\<in>{1::nat,2, 3}. x^2"

text \<open>
\<sqdot> El producto de los elementos del conjunto finito A  se denota por \<Prod>A y corresponde a (prod id A).\<close>

definition productoConj :: "nat set \<Rightarrow> nat" where
"productoConj S \<equiv> \<Prod>S"

value "productoConj {1::nat,2, 3}"

text \<open> Ejemplos
Sea A un conjunto finito de números naturales.
\<sqdot> productoConj A es el producto de los elementos de A.
\<sqdot> sumaCuadradosconj A es la suma de los cuadrados de los elementos A.\<close>

definition sumaCuadradosConj :: "nat set \<Rightarrow> nat" where
"sumaCuadradosConj S \<equiv> sum (\<lambda>x. x*x) S"

definition productoCuadradosConj :: "nat set \<Rightarrow> nat" where
"productoCuadradosConj S \<equiv> prod (\<lambda>x. x*x) S"

value "sumaCuadradosConj {1,2,3}"
value "productoCuadradosConj {1,2,3}"


text \<open>
Nota. Para simplificar lo que sigue, declaramos las anteriores
definiciones como reglas de simplificación.
\<close>

declare sumaConj_def[simp]
declare productoConj_def[simp]
declare sumaCuadradosConj_def[simp]

text \<open> Inducción sobre conjuntos finitos: 

Para demostrar que todos los conjuntos finitos tienen una propiedad P basta probar que:

\<sqdot> El conjunto vacío tiene la propiedad P.
\<sqdot> Si a un conjunto finito que tiene la propiedad P se le añade un
nuevo elemento, el conjunto obtenido sigue teniendo la propiedad P.

En forma de regla
                       \<sqdot> finite_induct: \<lbrakk>finite F;P {};
                         \<and>x F. \<lbrakk>finite F; x \<notin> F; P F\<rbrakk> =\<Rightarrow> P ({x} \<union> F)\<rbrakk> =\<Rightarrow> P F
\<close>
thm finite.induct

lemma "finite S \<Longrightarrow> \<forall>x\<in>S. x \<le> sumaConj S"
  by (induct rule: finite_induct) auto

text \<open>
Demostración estructurada:
\<close>

lemma sumaConj_acota: "finite S \<Longrightarrow> \<forall>x\<in>S. x \<le> sumaConj S"
proof (induct rule: finite_induct)
  show "\<forall>x \<in> {}. x \<le> sumaConj {}"  by simp
next
  fix x and F
  assume fF: "finite F" and xF: "x \<notin> F" and HI: "\<forall> x\<in>F. x \<le> sumaConj F"
  show "\<forall>y \<in> insert x F. y \<le> sumaConj (insert x F)"
  proof
    fix y
    assume h: "y \<in> insert x F"
    show "y \<le> sumaConj (insert x F)"
    proof (cases "y = x")
      assume "y = x"
      hence "y \<le> x + (sumaConj F)" by simp
      also have "\<dots> = sumaConj (insert x F)" using fF xF by simp
      finally show ?thesis.
    next
       assume "y \<noteq> x"
       hence "y \<in> F" using h by simp
       hence "y \<le> sumaConj F" using HI by blast
       also have "\<dots> \<le> x + (sumaConj F)" by simp
       also have "\<dots> = sumaConj (insert x F)" using fF xF by simp
       finally show ?thesis.
     qed
  qed
qed

subsection \<open> Más ejemplos de inducción sobre conjuntos finitos \<close>

text \<open>
En el caso del paso, "case (insert x F)" da nombre a las hipótesis:

\<sqdot> insert.hyps(1): finite F
\<sqdot> insert.hyps(2): x \<notin> F
\<sqdot> insert.hyps(3): la hipótesis de inducción, P F
\<sqdot> insert.prems: las premisas adicionales del lema, para insert x F
\<close>

text \<open>
Ejemplo 1. El cardinal de un conjunto finito es la suma de unos.
\<close>

lemma card_como_suma:
  assumes "finite A" 
  shows "card A = (\<Sum>x\<in>A. 1)"
  using assms 
proof (induct rule: finite_induct)
  case empty
  show "card {} = (\<Sum>x\<in>{}. 1)" by simp
next
  case (insert x F)
  have "card (insert x F) = card F + 1"
    using insert.hyps(1,2) by simp
  also have "\<dots> = (\<Sum>x\<in>F. 1) + 1"
    using insert.hyps(3) by simp
  also have "\<dots> = (\<Sum>y\<in>insert x F. 1)"
    using \<open>card (insert x F) = card F + 1\<close> by simp
  finally show ?case .
qed

text \<open> 
En ejemplo anterior, la hipótesis x \<notin> F es imprescindible: sin ella, card (insert x F)
no sería card F + 1.
\<close>

text \<open>
Ejemplo 2. La suma distribuye sobre +.
\<close>

lemma suma_de_sumas:
  assumes "finite A"
  shows "(\<Sum>x\<in>A. f x + g x) = (\<Sum>x\<in>A. f x) + (\<Sum>x\<in>A. (g x :: nat))"
  using assms
proof (induct rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x F)
  have "(\<Sum>y\<in>insert x F. f y + g y) = (f x + g x) + (\<Sum>y\<in>F. f y + g y)"
    using insert.hyps(1,2) by simp
  also have "\<dots> = (f x + g x) + ((\<Sum>y\<in>F. f y) + (\<Sum>y\<in>F. g y))"
    using insert.hyps(3) by simp
  also have "\<dots> = (f x + (\<Sum>y\<in>F. f y)) + (g x + (\<Sum>y\<in>F. g y))"
    by simp
  also have "\<dots> = (\<Sum>y\<in>insert x F. f y) + (\<Sum>y\<in>insert x F. g y)"
    using insert.hyps(1,2) by simp
  finally show ?case .
qed

text \<open>
Ejemplo 3. [Inducción con una premisa adicional]
Si todos los elementos de A son menores o iguales que k, la suma de A
es a lo sumo k veces el cardinal de A. La premisa también es usada  en
la inducción: en el paso aparece como insert.prems.
\<close>

lemma suma_acotada:
  assumes "finite A" and "\<forall>x\<in>A. x \<le> k"
  shows "\<Sum>A \<le> k * card (A :: nat set)"
  using assms
proof (induct rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x F)
  have "x \<le> k" using insert.prems by simp
  have "\<forall>y\<in>F. y \<le> k" using insert.prems by simp
  then have HI: "\<Sum>F \<le> k * card F" using insert.hyps(3) by simp
  have "\<Sum>(insert x F) = x + \<Sum>F"
    using insert.hyps(1,2) by simp
  also have "\<dots> \<le> k + k * card F"
    using \<open>x \<le> k\<close> HI by simp
  also have "\<dots> = k * card (insert x F)"
    using insert.hyps(1,2) by simp
  finally show ?case .
qed

text \<open>
Ejemplo 4. Todo conjunto finito no vacío de naturales tiene máximo.
Cuando F = {}, la hipótesis de inducción no sirve, porque su premisa
F \<noteq> {} es falsa; ese caso se resuelve aparte.
\<close>

lemma existe_maximo:
  assumes "finite A" and "A \<noteq> {}"
  shows "\<exists>m\<in>A. \<forall>x\<in>A. x \<le> (m :: nat)"
  using assms
proof (induct rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert a F)
  show ?case
  proof (cases "F = {}")
    case True
    then show ?thesis by simp
  next
    case False
    then obtain m where "m \<in> F" and m_max: "\<forall>x\<in>F. x \<le> m"
      using insert.hyps(3) by auto
    show ?thesis
    proof (cases "a \<le> m")
      case True
      then show ?thesis using \<open>m \<in> F\<close> m_max by auto
    next
      case False
      then have "\<forall>x\<in>insert a F. x \<le> a" using m_max by auto
      then show ?thesis by auto
    qed
  qed
qed

text \<open>
Ejemplo 5. El conjunto potencia de un conjunto finito con n elementos
tiene 2^n elementos (en la biblioteca es card_Pow). Los subconjuntos de
insert x F son los que no contienen x más los que sí lo contienen, y
hay tantos de unos como de otros.
\<close>

lemma card_partes:
  assumes "finite A"
  shows "card (Pow A) = 2 ^ card A"
  using assms
proof (induct rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x F)
  have "Pow (insert x F) = Pow F \<union> insert x ` Pow F"
    by (rule Pow_insert)
  moreover have "Pow F \<inter> insert x ` Pow F = {}"
    using insert.hyps(2) by auto
  moreover have "inj_on (insert x) (Pow F)"
    using insert.hyps(2) by (auto simp: inj_on_def)
  ultimately have "card (Pow (insert x F)) = card (Pow F) + card (Pow F)"
    using insert.hyps(1) by (simp add: card_Un_disjoint card_image)
  also have "\<dots> = 2 ^ card F + 2 ^ card F"
    using insert.hyps(3) by simp
  also have "\<dots> = 2 ^ card (insert x F)"
    using insert.hyps(1,2) by simp
  finally show ?case .
qed

lemma rev_finite_subset: "finite B \<Longrightarrow> A \<subseteq> B \<Longrightarrow> finite A"
proof (induct arbitrary: A rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert x F A)
  have A: "A \<subseteq> insert x F" and r: "A - {x} \<subseteq> F \<Longrightarrow> finite (A - {x})"
    by fact+
  show "finite A"
  proof cases
    assume x: "x \<in> A"
    with A have "A - {x} \<subseteq> F" by (simp add: subset_insert_iff)
    with r have "finite (A - {x})" .
    then have "finite (insert x (A - {x}))" ..
    also have "insert x (A - {x}) = A"
      using x by (rule insert_Diff)
    finally show ?thesis .
  next
    show ?thesis when "A \<subseteq> F"
      using that by fact
    assume "x \<notin> A"
    with A show "A \<subseteq> F"
      by (simp add: subset_insert_iff)
  qed
qed

subsection \<open>Definiciones por comprensión\<close>

text \<open>
El conjunto de los elementos que cumple la propiedad P se representa  {x. P}.

Reglas de comprensión (relación entre colección y pertenencia):
\<sqdot> mem_Collect_eq: (a \<in> {x. P x}) = P a
\<sqdot> Collect_mem_eq: {x. x \<in> A} = A.
\<close>

lemma "{x. P x \<or> x \<in> A} = {x. P x} \<union> A"
  by blast

lemma "{x. P x \<longrightarrow> Q x} = -{x. P x} \<union> {x. Q x}"
  by blast

text \<open>
Nota. Ejemplo con la sintaxis general de comprensión.
\<close>
lemma
"{p*q | p q. p \<in> prime \<and> q \<in> prime} =
{z. \<exists>p q. z = p*q \<and> p \<in> prime \<and> q \<in> prime}"
  by blast

text \<open>
En HOL, la notación conjuntista es azúcar sintáctica:

\<sqdot> x \<in> A es equivalente a A(x).
\<sqdot> {x. P} es equivalente a \<lambda>x. P.
\<close>

text \<open>
Definición. [Ejemplo de definición por comprensión]
El conjunto de los pares es el de los números n para los que existe un
m tal que n = 2*m.
\<close>

definition Pares :: "nat set" where
"Pares \<equiv> {n. \<exists>m. n = 2*m }"

text \<open>
Ejemplo. Los números 2 y 34 son pares.
\<close>
lemma
"2 \<in> Pares \<and> 34 \<in> Pares"
  by (simp add: Pares_def)

text \<open>
Definición. El conjunto de los impares es el de los números n para los
que existe un m tal que n = 2*m + 1.
\<close>

definition Impares :: "nat set" where
"Impares \<equiv> {n. \<exists>m. n = 2*m + 1 }"

text \<open>
Lema. [Ejemplo con las reglas de intersección y comprensión]
El conjunto de los pares es disjunto con el de los impares.
\<close>

lemma "x \<notin> (Pares \<inter> Impares)"
proof
  fix x assume S: "x \<in> (Pares \<inter> Impares)"
  hence "x \<in> Pares" by (rule IntD1)
  hence "\<exists>m. x = 2 * m" by (simp only: Pares_def mem_Collect_eq)
  then obtain p where p: "x = 2 * p"..
  from S have "x \<in> Impares" by (rule IntD2)
  hence "\<exists> m. x = 2 * m + 1" by (simp only: Impares_def mem_Collect_eq)
  then obtain q where q: "x = 2 * q + 1"..
  from p and q show "False" by arith
qed

subsection \<open> Cuantificadores acotados \<close>
text \<open>
Reglas de cuantificador universal acotado ("bounded"):

\<sqdot> ballI: (\<and>x. x \<in> A =\<Rightarrow> P x) =\<Rightarrow> \<forall>x\<in>A. P x
\<sqdot> bspec: \<lbrakk>\<forall>x\<in>A. P x; x \<in> A\<rbrakk> =\<Rightarrow> P x

Reglas de cuantificador existencial acotado ("bounded"):

\<sqdot> bexI: \<lbrakk>P x; x \<in> A\<rbrakk> =\<Rightarrow> \<exists>x\<in>A. P x
\<sqdot> bexE: \<lbrakk>\<exists>x\<in>A. P x; \<and>x. \<lbrakk>x \<in> A; P x\<rbrakk> =\<Rightarrow> Q\<rbrakk> =\<Rightarrow> Q

Reglas de la unión indexada:

\<sqdot> UN_iff: (b \<in> (\<Union>x\<in>A. B x)) = (\<exists>x\<in>A. b \<in> B x)
\<sqdot> UN_I: \<lbrakk>a \<in> A; b \<in> B a\<rbrakk>= \<Rightarrow> b \<in> (\<Union>x\<in>A. B x)
\<sqdot> UN_E: \<lbrakk>b \<in> (\<Union>x\<in>A. B x); \<and>x. \<lbrakk>x \<in> A; b \<in> B x\<rbrakk> =\<Rightarrow> R\<rbrakk>= \<Rightarrow> R

Reglas de la unión de una familia:
\<sqdot> Union_def: \<Union>S = (\<Union>x\<in>S. x)
\<sqdot> Union_iff: (A \<in> \<Union>C) = (\<exists>X\<in>C. A \<in> X)

Reglas de la intersección indexada:
\<sqdot> INT_iff: (b \<in> (\<Inter>x\<in>A. B x)) = (\<forall>x\<in>A. b \<in> B x)
\<sqdot> INT_I: (\<and>x. x \<in> A= \<Rightarrow> b \<in> B x) =\<Rightarrow> b \<in> (\<Inter>x\<in>A. B x)
\<sqdot> INT_E: \<lbrakk>b \<in> (\<Inter>x\<in>A. B x); b \<in> B a =\<Rightarrow> R; a \<notin> A =\<Rightarrow> R\<rbrakk>= \<Rightarrow> R

Reglas de la intersección de una familia:

\<sqdot> Inter_def: \<Inter>S = (\<Inter>x\<in>S. x)
\<sqdot> Inter_iff: (A \<in> \<Inter>C) = (\<forall>X\<in>C. A \<in> X)
Abreviaturas:
\<sqdot> "Collect P" es lo mismo que "{x. P}".
\<sqdot> "All P" es lo mismo que "\<forall>x. P x".
\<sqdot> "Ex P" es lo mismo que "\<exists>x. P x".

\<sqdot> "Ball A P" es lo mismo que "\<forall>x\<in>A. P x".
\<sqdot> "Bex A P" es lo mismo que "\<exists>x\<in>A. P x".
\<close>

subsection \<open> Conjuntos finitos y cardinalidad \<close>

text \<open>
El número de elementos de un conjunto finito A es el cardinal de A y
se representa por "card A".
Ejemplos de cardinales de conjuntos finitos.
\<close>
lemma
"card {} = 0 \<and>
card {4} = 1 \<and>
card {4,1} = 2 \<and>
x \<noteq> y \<Longrightarrow> card {x,y} = 2"
  by simp

text \<open>
Propiedades de cardinales:

\<sqdot> Cardinal de la unión de conjuntos finitos:
card_Un_Int: \<lbrakk>finite A; finite B\<rbrakk> =\<Rightarrow> card A + card B = card (A \<union> B) + card (A \<inter> B)"

\<sqdot> Cardinal del conjunto potencia:
card_Pow: finite  A=\<Rightarrow> card (Pow A) = 2 ^ card A
\<close>



section \<open> Relaciones \<close>

subsection \<open> Relaciones básicas \<close>

text \<open>
La teoría de relaciones es HOL/Relation.thy.\<close>

text \<open>
Las relaciones son conjuntos de pares.

Relación identidad:
\<sqdot> Id_def: Id \<equiv> {p. \<exists>x. p = (x,x)}

Composición de relaciones:
\<sqdot> rel_comp_def: r o s \<equiv> {(x,z). \<exists>y. (x, y) \<in> r \<and> (y, z) \<in> s}\<close>

text \<open>
Propiedades:
\<sqdot> R o Id: R o Id = R
\<sqdot> rel_comp_mono: \<lbrakk>r’ \<subseteq> r; s’ \<subseteq> s\<rbrakk> =\<Rightarrow> (r’ O s’) \<subseteq> (r O s)\<close>

text \<open>
Imagen inversa de una relación: \<close>
text \<open>
\<sqdot> converse-iff: ((a,b) \<in> r-1) = ((b,a) \<in> r)
Propiedad de la imagen inversa de una relación: \<close>
text \<open>
\<sqdot> converse-rel-comp: (r O s)-1 = s-1 o r-1
Imagen de un conjunto mediante una relación:
\<sqdot> Image-iff: (b \<in> r‘A) = (\<exists>x:A. (x, b) \<in> r)
Dominio de una relación:
\<sqdot> Domain-iff: (a \<in> Domain r) = (\<exists>y. (a, y) \<in> r)
\<close>
text \<open>
Rango de una relación: 
\<sqdot> Range-iff: (a \<in> Range r) = (\<exists>y. (y,a) \<in> r)\<close>

text \<open> Clausura reflexiva y transitiva \<close>

text
 \<open>
La teoría de la clausura reflexiva y transitiva de una relación es
HOL/Transitive_Closure.thy.\<close>

text  \<open>
Potencias de relaciones:
\<sqdot> R ^^ 0 = Id
\<sqdot> R ^^ (Suc n) = (R ^^ n) o R
\<close>
text  \<open>
La clausura reflexiva y transitiva de la relación r es la menor
solución de la ecuación:
\<close>
text  \<open>
Notación. En los textos escribimos r^* para la clausura reflexiva y
transitiva y r^+ para la clausura transitiva; en las fórmulas de
Isabelle se escriben \<^term>\<open>r\<^sup>*\<close> y \<^term>\<open>r\<^sup>+\<close>.

\<sqdot> rtrancl_unfold: r^* = Id \<union> (r^* O r)

Propiedades básicas de la clausura reflexiva y transitiva:

\<sqdot> rtrancl_refl: (a,a) \<in> r^*
\<sqdot> r_into_rtrancl: p \<in> r \<Longrightarrow> p \<in> r^*
\<sqdot> rtrancl_trans: \<lbrakk>(a,b) \<in> r^*; (b,c) \<in> r^*\<rbrakk> \<Longrightarrow> (a,c) \<in> r^*
\<close>
text  \<open>
Inducción sobre la clausura reflexiva y transitiva:
\<sqdot> rtrancl_induct:
                   \<lbrakk>(a,b) \<in> r^*; P a;
                    \<And>y z. \<lbrakk>(a,y) \<in> r^*; (y,z) \<in> r; P y\<rbrakk> \<Longrightarrow> P z\<rbrakk> \<Longrightarrow> P b
\<close>
text  \<open>
Idempotencia de la clausura reflexiva y transitiva:
\<sqdot> rtrancl_idemp: (r^*)^* = r^*

Reglas de introducción de la clausura transitiva:
\<sqdot> r_into_trancl': p \<in> r \<Longrightarrow> p \<in> r^+
\<sqdot> trancl_trans: \<lbrakk>(a,b) \<in> r^+; (b,c) \<in> r^+\<rbrakk> \<Longrightarrow> (a,c) \<in> r^+

Ejemplo de propiedad:
\<sqdot> trancl_converse: (r\<inverse>)^+ = (r^+)\<inverse>
\<close>

lemma rtrancl_converseD: "(x,y) \<in> (r\<inverse>)\<^sup>* \<Longrightarrow> (y,x) \<in> r\<^sup>*"
proof (induct rule: rtrancl_induct)
  show "(x,x) \<in> r\<^sup>*" by (rule rtrancl_refl)
next
  fix y z
  assume h1: "(x,y) \<in> (r\<inverse>)\<^sup>*" and h2: "(y,z) \<in> r\<inverse>" and h3:"(y,x) \<in> r\<^sup>*"
  show "(z,x) \<in> r\<^sup>*"
  proof (rule rtrancl_trans)
    show "(z,y) \<in> r\<^sup>*"
      using h2 by auto 
next
    show "(y,x) \<in> r\<^sup>*" using h3  by simp
  qed
qed

lemma rtrancl_converseI: "(y,x) \<in> r\<^sup>* \<Longrightarrow> (x,y) \<in> (r\<inverse>)\<^sup>*"
proof (induct rule:rtrancl_induct)
  show "(y,y) \<in> (r\<inverse>)\<^sup>*" by (rule rtrancl_refl)
next
  fix u z
  assume h1:  "(y,u) \<in> r\<^sup>*" and h2: "(u,z) \<in> r" and h3: "(u,y) \<in> (r\<inverse>)\<^sup>*"
  show "(z,y) \<in> (r\<inverse>)\<^sup>*"
  proof (rule rtrancl_trans)
    show "(z,u) \<in> (r\<inverse>)\<^sup>*" using h2  by auto
  next
    show "(u,y) \<in> (r\<inverse>)\<^sup>*" using h3 by simp
  qed
qed


text \<open>
El teorema que se desea demostrar es que la clausura reflexiva y
transitiva conmuta con la inversa (rtrancl-converse). Para
demostrarlo introducimos dos lemas auxiliares: rtrancl-converseD y
rtrancl-converseI.
\<close>

theorem rtrancl_converse: "(r\<inverse>)\<^sup>* = (r\<^sup>*)\<inverse>"
proof
  show "(r\<inverse>)\<^sup>* \<subseteq> (r\<^sup>*)\<inverse>" by (auto simp add:rtrancl_converseD)
next
  show "(r\<^sup>*)\<inverse> \<subseteq> (r\<inverse>)\<^sup>*"
  by (auto simp add:rtrancl_converseI)
qed

text \<open>
Puede demostrarse de manera más corta como sigue:
\<close>
theorem "(r\<inverse>)\<^sup>* = (r\<^sup>*)\<inverse>"
  by (auto intro: rtrancl_converseI dest: rtrancl_converseD)

section \<open> Relaciones bien fundamentadas e inducción \<close>
text \<open>
La teoría de las relaciones bien fundamentadas es
HOL/Wellfounded_Relations.thy.
La relación-objeto "less_than" es el orden de los naturales que es
bien fundamentada:
\<sqdot> less_than_iff: ((x,y) \<in> less_than) = (x < y)
\<sqdot> wf_less_than: wf less_than
Notas sobre medidas:
\<sqdot> Imagen inversa de una relación mediante una función:
\<sqdot> inv_image_def: inv_image r f \<equiv> {(x,y). (f x,f y) \<in> r
\<sqdot> Conservación de la buena fundamentación:
\<sqdot> wf_inv_image: wf r= \<Rightarrow> wf (inv_image r f)
\<sqdot> Definición de la medida:
\<sqdot> measure_def: measure \<equiv> inv_image less_than
\<sqdot> Buena fundamentación de la medida:
\<sqdot> wf_measure: wf (measure f)
\<close>
text \<open>
Notas sobre el producto lexicográfico:
\<sqdot> Definición del producto lexicográfico (lex_prod_def):
ra <*lex*> rb \<equiv> {((a,b),(a’,b’)). (a,a’) \<in> ra \<or>
(a = a’ \<and> (b,b’) \<in> rb)}
\<sqdot> Conservación de la buena fundamentación:
\<sqdot> wf_lex_prod: \<lbrakk>wf ra; wf rb\<rbrakk>= \<Rightarrow> wf (ra <*lex*> rb)
El orden de multiconjuntos está en la teoría HOL/Library/Multiset.thy.
Inducción sobre relaciones bien fundamentadas:
\<sqdot> wf_induct: \<lbrakk>wf r; \<and>x. (\<and>y. (y,x) \<in> r= \<Rightarrow> P y)= \<Rightarrow> P x\<rbrakk>= \<Rightarrow> P a
\<close>

text \<open>
Notas sobre la imagen de una función:
\<close>
definition mi_imagen :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a set \<Rightarrow> 'b set" where
  "mi_imagen f A = Finite_Set.fold (\<lambda>x B. insert (f x) B) {} A"

text \<open>
mi_imagen f A es la imagen de A por f, construida con un plegado
(fold) sobre el conjunto finito A: se parte de {} y por cada x de A se
añade f x. Por ejemplo, para A = {1,2,3} y f x = x*x:

    {}  \<rightarrow>  {1}  \<rightarrow>  {1,4}  \<rightarrow>  {1,4,9}

Un conjunto no tiene orden, así que el plegado solo tiene sentido si el
resultado no depende del orden en que se recorren los elementos. Aquí se
cumple: añadir f x y luego f y da lo mismo que en el orden contrario. En
Isabelle eso se declara con comp_fun_commute.
\<close>

interpretation mi_imagen_conm: comp_fun_commute "\<lambda>x B. insert (f x) B"
  by unfold_locales auto

text \<open>
Con eso salen las dos ecuaciones que definen mi_imagen recursivamente:
\<close>

lemma mi_imagen_vacio: "mi_imagen f {} = {}"
  by (simp add: mi_imagen_def)

lemma mi_imagen_insert:
  "\<lbrakk>finite A; x \<notin> A\<rbrakk> \<Longrightarrow> mi_imagen f (insert x A) = insert (f x) (mi_imagen f A)"
  by (simp add: mi_imagen_def)

lemma "mi_imagen (\<lambda>x. x*x) {1,2,3::nat} = {1,4,9}"
  by (simp add: mi_imagen_def)

text \<open>
Por inducción sobre conjuntos finitos, mi_imagen coincide con la imagen
de la biblioteca, f ` A:
\<close>

lemma mi_imagen_es_imagen: "finite A \<Longrightarrow> mi_imagen f A = f ` A"
  by (induct rule: finite_induct) (simp_all add: mi_imagen_def)

text \<open>
- Finite_Set.fold devuelve el valor inicial cuando el conjunto es
infinito,

- Finite_Set.fold g z A = (if finite A then \<dots> else z)

- Sobre un conjunto infinito mi_imagen da {}, aunque la imagen
real no sea vacía. Por eso hace falta la hipótesis finite A. Es la misma
convención que hace que sum valga 0 en un conjunto infinito.
\<close>

lemma "mi_imagen (\<lambda>x. x) (UNIV :: nat set) = {}"
  by (simp add: mi_imagen_def)

end
