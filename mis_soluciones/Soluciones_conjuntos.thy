(* Conjuntos --- soluciones.
   Basados en la teoría vista en clase isabelle/conjuntos.thy.
   Dificultad: [*] básico, [**] medio, [***] avanzado. *)

theory Soluciones_conjuntos
  imports Main
begin

chapter \<open>Conjuntos --- soluciones\<close>

section \<open>Definiciones vistas en clase\<close>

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

lemma ejercicio_A1: "A \<inter> B \<subseteq> A \<union> B"
proof (rule subsetI)
  fix x
  assume "x \<in> A \<inter> B"
  then have "x \<in> A" by (rule IntD1)
  then show "x \<in> A \<union> B" by (rule UnI1)
qed

lemma ejercicio_A2: "A \<inter> B = B \<inter> A"
proof (rule equalityI)
  show "A \<inter> B \<subseteq> B \<inter> A"
  proof (rule subsetI)
    fix x
    assume h: "x \<in> A \<inter> B"
    from h have hB: "x \<in> B" by (rule IntD2)
    from h have hA: "x \<in> A" by (rule IntD1)
    from hB hA show "x \<in> B \<inter> A" by (rule IntI)
  qed
next
  show "B \<inter> A \<subseteq> A \<inter> B"
  proof (rule subsetI)
    fix x
    assume h: "x \<in> B \<inter> A"
    from h have hA: "x \<in> A" by (rule IntD2)
    from h have hB: "x \<in> B" by (rule IntD1)
    from hA hB show "x \<in> A \<inter> B" by (rule IntI)
  qed
qed

lemma ejercicio_A3: "A \<union> (B \<inter> C) = (A \<union> B) \<inter> (A \<union> C)"
proof (rule equalityI)
  show "A \<union> (B \<inter> C) \<subseteq> (A \<union> B) \<inter> (A \<union> C)"
  proof (rule subsetI)
    fix x
    assume "x \<in> A \<union> (B \<inter> C)"
    then show "x \<in> (A \<union> B) \<inter> (A \<union> C)"
    proof (rule UnE)
      assume hA: "x \<in> A"
      from hA have h1: "x \<in> A \<union> B" by (rule UnI1)
      from hA have h2: "x \<in> A \<union> C" by (rule UnI1)
      from h1 h2 show "x \<in> (A \<union> B) \<inter> (A \<union> C)" by (rule IntI)
    next
      assume hBC: "x \<in> B \<inter> C"
      from hBC have "x \<in> B" by (rule IntD1)
      then have h1: "x \<in> A \<union> B" by (rule UnI2)
      from hBC have "x \<in> C" by (rule IntD2)
      then have h2: "x \<in> A \<union> C" by (rule UnI2)
      from h1 h2 show "x \<in> (A \<union> B) \<inter> (A \<union> C)" by (rule IntI)
    qed
  qed
next
  show "(A \<union> B) \<inter> (A \<union> C) \<subseteq> A \<union> (B \<inter> C)"
  proof (rule subsetI)
    fix x
    assume h: "x \<in> (A \<union> B) \<inter> (A \<union> C)"
    from h have "x \<in> A \<union> B" by (rule IntD1)
    then show "x \<in> A \<union> (B \<inter> C)"
    proof (rule UnE)
      assume "x \<in> A"
      then show "x \<in> A \<union> (B \<inter> C)" by (rule UnI1)
    next
      assume hB: "x \<in> B"
      from h have "x \<in> A \<union> C" by (rule IntD2)
      then show "x \<in> A \<union> (B \<inter> C)"
      proof (rule UnE)
        assume "x \<in> A"
        then show "x \<in> A \<union> (B \<inter> C)" by (rule UnI1)
      next
        assume hC: "x \<in> C"
        from hB hC have "x \<in> B \<inter> C" by (rule IntI)
        then show "x \<in> A \<union> (B \<inter> C)" by (rule UnI2)
      qed
    qed
  qed
qed

lemma ejercicio_A4: "- (A \<union> B) = - A \<inter> - B"
proof (rule equalityI)
  show "- (A \<union> B) \<subseteq> - A \<inter> - B"
  proof (rule subsetI)
    fix x
    assume "x \<in> - (A \<union> B)"
    then have h: "x \<notin> A \<union> B" by (rule ComplD)
    have hA: "x \<in> - A"
    proof (rule ComplI)
      assume "x \<in> A"
      then have "x \<in> A \<union> B" by (rule UnI1)
      from h this show False by (rule notE)
    qed
    have hB: "x \<in> - B"
    proof (rule ComplI)
      assume "x \<in> B"
      then have "x \<in> A \<union> B" by (rule UnI2)
      from h this show False by (rule notE)
    qed
    from hA hB show "x \<in> - A \<inter> - B" by (rule IntI)
  qed
next
  show "- A \<inter> - B \<subseteq> - (A \<union> B)"
  proof (rule subsetI)
    fix x
    assume h: "x \<in> - A \<inter> - B"
    show "x \<in> - (A \<union> B)"
    proof (rule ComplI)
      assume "x \<in> A \<union> B"
      then show False
      proof (rule UnE)
        assume hA: "x \<in> A"
        from h have "x \<in> - A" by (rule IntD1)
        then have "x \<notin> A" by (rule ComplD)
        from this hA show False by (rule notE)
      next
        assume hB: "x \<in> B"
        from h have "x \<in> - B" by (rule IntD2)
        then have "x \<notin> B" by (rule ComplD)
        from this hB show False by (rule notE)
      qed
    qed
  qed
qed

lemma ejercicio_A5: "A \<subseteq> B \<Longrightarrow> - B \<subseteq> - A"
proof (rule subsetI)
  fix x
  assume hAB: "A \<subseteq> B"
  assume "x \<in> - B"
  then have hnotB: "x \<notin> B" by (rule ComplD)
  show "x \<in> - A"
  proof (rule ComplI)
    assume "x \<in> A"
    with hAB have "x \<in> B" by (rule subsetD)
    from hnotB this show False by (rule notE)
  qed
qed

lemma ejercicio_A6: "A \<subseteq> B \<longleftrightarrow> A \<union> B = B"
proof (rule iffI)
  assume hAB: "A \<subseteq> B"
  show "A \<union> B = B"
  proof (rule equalityI)
    show "A \<union> B \<subseteq> B"
    proof (rule subsetI)
      fix x
      assume "x \<in> A \<union> B"
      then show "x \<in> B"
      proof (rule UnE)
        assume "x \<in> A"
        with hAB show "x \<in> B" by (rule subsetD)
      next
        assume "x \<in> B"
        then show "x \<in> B" .
      qed
    qed
  next
    show "B \<subseteq> A \<union> B"
    proof (rule subsetI)
      fix x
      assume "x \<in> B"
      then show "x \<in> A \<union> B" by (rule UnI2)
    qed
  qed
next
  assume h: "A \<union> B = B"
  show "A \<subseteq> B"
  proof (rule subsetI)
    fix x
    assume "x \<in> A"
    then have "x \<in> A \<union> B" by (rule UnI1)
    from h this show "x \<in> B" by (rule subst)
  qed
qed

text \<open>
  Ejercicio A7 (contraejemplo): la diferencia no es asociativa.
  Tomando \<open>A = {a}\<close>, \<open>B = {a}\<close> y \<open>C = {a}\<close>:
  \<^item> \<open>A - (B - C) = {a} - ({a} - {a}) = {a} - {} = {a}\<close>,
  \<^item> \<open>(A - B) - C = ({a} - {a}) - {a} = {} - {a} = {}\<close>.
  Como \<open>{a} \<noteq> {}\<close>, en general \<open>A - (B - C) \<noteq> (A - B) - C\<close>.
\<close>

lemma ejercicio_A7: "A - (B \<union> C) = (A - B) - C"
proof (rule equalityI)
  show "A - (B \<union> C) \<subseteq> (A - B) - C"
  proof (rule subsetI)
    fix x
    assume h: "x \<in> A - (B \<union> C)"
    from h have hA: "x \<in> A" by (rule DiffD1)
    have hnotB: "x \<notin> B"
    proof (rule notI)
      assume "x \<in> B"
      then have "x \<in> B \<union> C" by (rule UnI1)
      from h this show False by (rule DiffD2)
    qed
    from hA hnotB have hAB: "x \<in> A - B" by (rule DiffI)
    have hnotC: "x \<notin> C"
    proof (rule notI)
      assume "x \<in> C"
      then have "x \<in> B \<union> C" by (rule UnI2)
      from h this show False by (rule DiffD2)
    qed
    from hAB hnotC show "x \<in> (A - B) - C" by (rule DiffI)
  qed
next
  show "(A - B) - C \<subseteq> A - (B \<union> C)"
  proof (rule subsetI)
    fix x
    assume h: "x \<in> (A - B) - C"
    from h have hAB: "x \<in> A - B" by (rule DiffD1)
    from hAB have hA: "x \<in> A" by (rule DiffD1)
    have hnotBC: "x \<notin> B \<union> C"
    proof (rule notI)
      assume "x \<in> B \<union> C"
      then show False
      proof (rule UnE)
        assume "x \<in> B"
        from hAB this show False by (rule DiffD2)
      next
        assume "x \<in> C"
        from h this show False by (rule DiffD2)
      qed
    qed
    from hA hnotBC show "x \<in> A - (B \<union> C)" by (rule DiffI)
  qed
qed

lemma ejercicio_A8: "A \<inter> (B - C) = (A \<inter> B) - C"
  by blast

lemma ejercicio_A9: "A \<subseteq> B \<Longrightarrow> A \<inter> - B = {}"
proof (rule equalityI)
  assume hAB: "A \<subseteq> B"
  show "A \<inter> - B \<subseteq> {}"
  proof (rule subsetI)
    fix x
    assume h: "x \<in> A \<inter> - B"
    from h have "x \<in> A" by (rule IntD1)
    with hAB have hB: "x \<in> B" by (rule subsetD)
    from h have "x \<in> - B" by (rule IntD2)
    then have "x \<notin> B" by (rule ComplD)
    from this hB have False by (rule notE)
    then show "x \<in> {}" by (rule FalseE)
  qed
next
  show "{} \<subseteq> A \<inter> - B" by (rule empty_subsetI)
qed


section \<open>Parte B --- Comprensión y cuantificadores acotados\<close>

lemma ejercicio_B1a: "n \<in> Pares \<union> Impares"
proof (induct n)
  have "0 = 2 * (0 :: nat)" by simp
  then have "0 \<in> Pares" by (auto simp: Pares_def)
  then show "0 \<in> Pares \<union> Impares" by (rule UnI1)
next
  fix n
  assume ih: "n \<in> Pares \<union> Impares"
  from ih show "Suc n \<in> Pares \<union> Impares"
  proof (rule UnE)
    assume "n \<in> Pares"
    then obtain m where "n = 2 * m" by (auto simp: Pares_def)
    then have "Suc n = 2 * m + 1" by simp
    then have "Suc n \<in> Impares" by (auto simp: Impares_def)
    then show "Suc n \<in> Pares \<union> Impares" by (rule UnI2)
  next
    assume "n \<in> Impares"
    then obtain m where "n = 2 * m + 1" by (auto simp: Impares_def)
    then have "Suc n = 2 * (m + 1)" by simp
    then have "\<exists>k. Suc n = 2 * k" by (rule exI)
    then have "Suc n \<in> Pares" by (simp add: Pares_def)
    then show "Suc n \<in> Pares \<union> Impares" by (rule UnI1)
  qed
qed

lemma ejercicio_B1: "Pares \<union> Impares = UNIV"
  using ejercicio_B1a by auto

lemma ejercicio_B2: "{x. P x \<and> Q x} = {x. P x} \<inter> {x. Q x}"
  by auto

lemma ejercicio_B3: "(\<forall>x\<in>A \<union> B. P x) \<longleftrightarrow> (\<forall>x\<in>A. P x) \<and> (\<forall>x\<in>B. P x)"
proof (rule iffI)
  assume h: "\<forall>x\<in>A \<union> B. P x"
  have hA: "\<forall>x\<in>A. P x"
  proof (rule ballI)
    fix x
    assume "x \<in> A"
    then have "x \<in> A \<union> B" by (rule UnI1)
    with h show "P x" by (rule bspec)
  qed
  have hB: "\<forall>x\<in>B. P x"
  proof (rule ballI)
    fix x
    assume "x \<in> B"
    then have "x \<in> A \<union> B" by (rule UnI2)
    with h show "P x" by (rule bspec)
  qed
  from hA hB show "(\<forall>x\<in>A. P x) \<and> (\<forall>x\<in>B. P x)" by (rule conjI)
next
  assume h: "(\<forall>x\<in>A. P x) \<and> (\<forall>x\<in>B. P x)"
  show "\<forall>x\<in>A \<union> B. P x"
  proof (rule ballI)
    fix x
    assume "x \<in> A \<union> B"
    then show "P x"
    proof (rule UnE)
      assume hA: "x \<in> A"
      from h have "\<forall>x\<in>A. P x" by (rule conjunct1)
      from this hA show "P x" by (rule bspec)
    next
      assume hB: "x \<in> B"
      from h have "\<forall>x\<in>B. P x" by (rule conjunct2)
      from this hB show "P x" by (rule bspec)
    qed
  qed
qed

lemma ejercicio_B4: "(\<exists>x\<in>A \<union> B. P x) \<longleftrightarrow> (\<exists>x\<in>A. P x) \<or> (\<exists>x\<in>B. P x)"
proof (rule iffI)
  assume "\<exists>x\<in>A \<union> B. P x"
  then show "(\<exists>x\<in>A. P x) \<or> (\<exists>x\<in>B. P x)"
  proof (rule bexE)
    fix x
    assume "x \<in> A \<union> B" and hP: "P x"
    from \<open>x \<in> A \<union> B\<close> show "(\<exists>x\<in>A. P x) \<or> (\<exists>x\<in>B. P x)"
    proof (rule UnE)
      assume "x \<in> A"
      with hP have "\<exists>x\<in>A. P x" by (rule bexI)
      then show "(\<exists>x\<in>A. P x) \<or> (\<exists>x\<in>B. P x)" by (rule disjI1)
    next
      assume "x \<in> B"
      with hP have "\<exists>x\<in>B. P x" by (rule bexI)
      then show "(\<exists>x\<in>A. P x) \<or> (\<exists>x\<in>B. P x)" by (rule disjI2)
    qed
  qed
next
  assume "(\<exists>x\<in>A. P x) \<or> (\<exists>x\<in>B. P x)"
  then show "\<exists>x\<in>A \<union> B. P x"
  proof (rule disjE)
    assume "\<exists>x\<in>A. P x"
    then show "\<exists>x\<in>A \<union> B. P x"
    proof (rule bexE)
      fix x
      assume "x \<in> A" and hP: "P x"
      from \<open>x \<in> A\<close> have "x \<in> A \<union> B" by (rule UnI1)
      with hP show "\<exists>x\<in>A \<union> B. P x" by (rule bexI)
    qed
  next
    assume "\<exists>x\<in>B. P x"
    then show "\<exists>x\<in>A \<union> B. P x"
    proof (rule bexE)
      fix x
      assume "x \<in> B" and hP: "P x"
      from \<open>x \<in> B\<close> have "x \<in> A \<union> B" by (rule UnI2)
      with hP show "\<exists>x\<in>A \<union> B. P x" by (rule bexI)
    qed
  qed
qed

lemma ejercicio_B5: "(\<Union>x\<in>A. B x) \<subseteq> C \<longleftrightarrow> (\<forall>x\<in>A. B x \<subseteq> C)"
  by blast

lemma ejercicio_B6: "Pow (A \<inter> B) = Pow A \<inter> Pow B"
  by auto

text \<open>
  Ejercicio B7 (contraejemplo): el conjunto potencia no distribuye sobre
  la unión. Tomando \<open>A = {0::nat}\<close> y \<open>B = {1}\<close>, el subconjunto
  \<open>{0, 1}\<close> pertenece a \<open>Pow (A \<union> B)\<close>, pero no pertenece ni a \<open>Pow A\<close>
  (porque \<open>1 \<notin> A\<close>) ni a \<open>Pow B\<close> (porque \<open>0 \<notin> B\<close>); por tanto,
  \<open>Pow (A \<union> B) \<noteq> Pow A \<union> Pow B\<close>.
\<close>

lemma ejercicio_B7: "Pow A \<union> Pow B \<subseteq> Pow (A \<union> B)"
  by auto


section \<open>Parte C --- Conjuntos finitos, sumas e inducción\<close>

lemma ejercicio_C1:
  assumes "finite A" and "finite B"
  shows "card (A \<union> B) \<le> card A + card B"
  using card_Un_Int[OF assms] by linarith

lemma ejercicio_C2:
  assumes "finite A"
  shows "(\<Sum>x\<in>A. c * f x) = c * (\<Sum>x\<in>A. (f x :: nat))"
  using assms
proof (induct rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x F)
  have "(\<Sum>y\<in>insert x F. c * f y) = c * f x + (\<Sum>y\<in>F. c * f y)"
    using insert.hyps by simp
  also have "... = c * f x + c * (\<Sum>y\<in>F. f y)"
    using insert.hyps by simp
  also have "... = c * (f x + (\<Sum>y\<in>F. f y))"
    by (simp add: algebra_simps)
  also have "... = c * (\<Sum>y\<in>insert x F. f y)"
    using insert.hyps by simp
  finally show ?case .
qed

lemma ejercicio_C3:
  assumes "finite A"
      and "\<forall>x\<in>A. f x \<le> g x"
  shows "(\<Sum>x\<in>A. f x) \<le> (\<Sum>x\<in>A. (g x :: nat))"
  using assms
proof (induct rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x F)
  have hx: "f x \<le> g x" using insert.prems by simp
  have hF: "(\<Sum>y\<in>F. f y) \<le> (\<Sum>y\<in>F. g y)"
    using insert.hyps insert.prems by simp
  have "(\<Sum>y\<in>insert x F. f y) = f x + (\<Sum>y\<in>F. f y)"
    using insert.hyps by simp
  also have "... \<le> g x + (\<Sum>y\<in>F. g y)"
    using hx hF by (rule add_le_mono)
  also have "... = (\<Sum>y\<in>insert x F. g y)"
    using insert.hyps by simp
  finally show ?case .
qed

lemma ejercicio_C4:
  assumes "finite A"
  shows "even (\<Sum>x\<in>A. 2 * (f x :: nat))"
  using ejercicio_C2[OF assms, where c=2 and f=f] by simp

lemma ejercicio_C5:
  assumes "finite A"
      and "0 \<notin> A"
  shows "card A \<le> \<Sum>(A :: nat set)"
  using assms
proof (induct rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x F)
  have hx: "1 \<le> x" using insert.prems by auto
  have hF: "card F \<le> \<Sum>F" using insert.hyps insert.prems by simp
  have "card (insert x F) = 1 + card F" using insert.hyps by simp
  also have "... \<le> x + \<Sum>F"
    using hx hF by (rule add_le_mono)
  also have "... = \<Sum>(insert x F)" using insert.hyps by simp
  finally show ?case .
qed

lemma ejercicio_C6:
  assumes "finite A"
      and "A \<noteq> {}"
  shows "\<exists>m\<in>A. \<forall>x\<in>A. (m :: nat) \<le> x"
  using assms
proof (induct rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert x F)
  show ?case
  proof (cases "F = {}")
    case True
    then show ?thesis by simp
  next
    case False
    then obtain m where hm: "m \<in> F" and hmin: "\<forall>y\<in>F. m \<le> y"
      using insert.hyps by auto
    show ?thesis
    proof (cases "x \<le> m")
      case True
      then have "\<forall>y\<in>insert x F. x \<le> y" using hmin by auto
      then show ?thesis by auto
    next
      case False
      then have "\<forall>y\<in>insert x F. m \<le> y" using hmin by auto
      with hm show ?thesis by auto
    qed
  qed
qed

lemma ejercicio_C7:
  assumes "finite A" and "finite B"
  shows "sumaConj (A \<union> B) + sumaConj (A \<inter> B) = sumaConj A + sumaConj B"
  by (simp add: sumaConj_def assms sum.union_inter)

lemma ejercicio_C8: "2 * (\<Sum>i\<in>{0..n}. i) = n * (n + 1 :: nat)"
proof (induct n)
  case 0
  show ?case by simp
next
  case (Suc n)
  have "2 * (\<Sum>i\<in>{0..Suc n}. i) = 2 * ((\<Sum>i\<in>{0..n}. i) + Suc n)"
    by (simp add: sum.atLeast0_atMost_Suc)
  also have "... = 2 * (\<Sum>i\<in>{0..n}. i) + 2 * Suc n"
    by (simp add: algebra_simps)
  also have "... = n * (n + 1) + 2 * Suc n"
    using Suc.hyps by simp
  also have "... = Suc n * (Suc n + 1)"
    by (simp add: algebra_simps)
  finally show ?case .
qed

lemma ejercicio_C9: "finite A \<Longrightarrow> card (mi_imagen f A) \<le> card A"
  by (simp add: mi_imagen_es_imagen card_image_le)


section \<open>Parte D --- Relaciones\<close>

lemma ejercicio_D1: "\<lbrakk>(x,y) \<in> r; (y,z) \<in> r\<rbrakk> \<Longrightarrow> (x,z) \<in> r\<^sup>*"
proof -
  assume "(x,y) \<in> r" and "(y,z) \<in> r"
  from \<open>(x,y) \<in> r\<close> have h1: "(x,y) \<in> r\<^sup>*" by (rule r_into_rtrancl)
  from \<open>(y,z) \<in> r\<close> have h2: "(y,z) \<in> r\<^sup>*" by (rule r_into_rtrancl)
  from h1 h2 show "(x,z) \<in> r\<^sup>*" by (rule rtrancl_trans)
qed

lemma ejercicio_D2:
  assumes rs: "r \<subseteq> s"
      and "(x,y) \<in> r\<^sup>*"
  shows "(x,y) \<in> s\<^sup>*"
  using \<open>(x,y) \<in> r\<^sup>*\<close>
proof (induct rule: rtrancl_induct)
  case base
  show "(x,x) \<in> s\<^sup>*" by (rule rtrancl_refl)
next
  case (step y z)
  from rs and \<open>(y,z) \<in> r\<close> have "(y,z) \<in> s" by (rule subsetD)
  then have "(y,z) \<in> s\<^sup>*" by (rule r_into_rtrancl)
  with \<open>(x,y) \<in> s\<^sup>*\<close> show "(x,z) \<in> s\<^sup>*" by (rule rtrancl_trans)
qed

lemma ejercicio_D3: "Id \<subseteq> r\<^sup>*"
proof (rule subsetI)
  fix p
  show "p \<in> Id \<Longrightarrow> p \<in> r\<^sup>*"
  proof (erule IdE)
    fix x
    assume "p = (x, x)"
    moreover have "(x, x) \<in> r\<^sup>*" by (rule rtrancl_refl)
    ultimately show "p \<in> r\<^sup>*" by simp
  qed
qed

end
