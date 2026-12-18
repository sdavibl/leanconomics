# Registro de progresso — Carroll (2015), contratos lineares robustos

Cada entrada tem data (fuso local); o horário aparece quando foi registrado. Status dos achados:
**[lido no artigo]**, **[hipótese]**, **[verificado com `lake build`]**.

---

## 2026-12-17 — Início e leitura do artigo

- Branch `carroll-2015` criada a partir de `main`. `lean-toolchain`, `lake-manifest.json` e
  `.gitignore` copiados de `holmstrom-r1`; `lakefile.toml` com a biblioteca `CarrollProofs`.
  O Mathlib já compilado em `.lake/` foi reaproveitado. [verificado com `lake build`]
- O PDF usado é a versão de trabalho de 21 de dezembro de 2012. O resultado formalizado é o
  Teorema 2.3 dessa versão, que corresponde ao teorema principal da versão publicada na AER;
  a numeração da AER não foi conferida. [lido no artigo]
- Setup (Seção 2.2): `Y` compacto com `min Y = 0`; ação `(F, c) ∈ Δ(Y) × ℝ₊`; tecnologia é
  um compacto; o principal conhece `A₀` e considera qualquer compacto `A ⊇ A₀`; contrato
  `w : Y → ℝ₊` contínuo; o agente desempata a favor do principal; `V_P(w) = inf_A V_P(w|A)`.
  Não trivialidade: existe `(F, c) ∈ A₀` com `E_F[y] - c > 0`. [lido no artigo]
- Teorema 2.3: (1) existe contrato linear ótimo; (2) com suporte completo, todo contrato
  ótimo é linear. O Apêndice A traz uma prova da etapa principal sem separação de
  hiperplanos (mistura da ação escolhida em `A₀` com `δ₀`). [lido no artigo]

## 2026-12-17 — Modelo e escolha do agente

- `Model.lean`: `Y : Finset ℝ` com `0 ∈ Y` e saídas não negativas; ação
  `(Y → ℝ) × ℝ`; `F ∈ stdSimplex ℝ Y`; contrato `w : Y → ℝ` com `w ≥ 0` (em vez de `ℝ≥0`,
  para evitar coerções). `VPA w A = sSup` dos payoffs do principal sobre as ações ótimas do
  agente; `VP w = ⨅` sobre as tecnologias compactas que contêm `A₀`.
  [verificado com `lake build`]
- `Choice.lean`: ação ótima existe em tecnologia compacta (`IsCompact.exists_isMaxOn`);
  `V_P` fica entre `-bound w` e `max Y`; `VP_le_of_strict` (natureza acrescenta uma ação
  estritamente preferida); `exists_best_A₀` (ação escolhida em `A₀`, desempate favorável).
  [verificado com `lake build`]

## 2026-12-17 — Apêndice A

- `Compare.lean :: Setup.exists_linear_ge`: para todo contrato `w` existe `α ∈ [0,1]` com
  `V_P(w) ≤ V_P(α y)`. Se `V_P(w) ≤ 0`, basta `α = 1`. Senão
  `α = E_{F₀}[w] / E_{F₀}[y]`, e para cada tecnologia há três casos: `E_F[y] ≥ E_{F₀}[y]`,
  empate do agente com `(F₀, c₀)`, ou a natureza acrescenta `(t F₀ + (1-t) δ₀, c)`.
  [verificado com `lake build`]

## 2026-12-17 03:26 — Teorema 2.3, primeira parte

- `Linear.lean`: cota inferior (2.1) `le_VP_lin`; contrato zero `le_VP_lin_zero`;
  cota superior `VP_lin_le_M`, com `M = max_{A₀} φ` e `φ(F,c) = (√E_F[y] - √c)²` se
  `c ≤ E_F[y]` (fórmula 2.11), senão `0`. A cota superior usa a desigualdade das médias e,
  para a natureza, uma mistura de `δ₀` com `δ_{max Y}` de média logo acima de `u₀ / α`; o
  `ε` do artigo vira `le_of_forall_pos_le_add`. [verificado com `lake build`]
- `Theorem.lean :: Setup.exists_optimal_linear`: existe `α ∈ [0,1]` com `V_P(α y) = M` e
  `V_P(w) ≤ V_P(α y)` para todo contrato. A participação é `√c* / √E*` para a ação que
  maximiza `φ` (ou `0` se ela não tem custo, ou `1` se `M = 0`). Não usa a não trivialidade.
  [verificado com `lake build`]
- `Setup.optimal_guarantee_pos`: com não trivialidade, a garantia ótima é positiva.
  [verificado com `lake build`]
- `Example.lean`: `Y = {0, 1}`, `A₀ = {(δ₁, 1/4)}`; `V_P((1/2) y) = 1/4` e esse contrato é
  ótimo. [verificado com `lake build`]
- `Checks.lean`: todos os resultados dependem só de `propext`, `Classical.choice` e
  `Quot.sound`. [verificado com `lake env lean CarrollProofs/Checks.lean`]

## 2026-12-17 — Teorema 2.3, segunda parte

- `Uniqueness.lean :: Setup.optimal_is_linear`: com não trivialidade e suporte completo
  (`FullSupport`: toda ação de `A₀` diferente de `(δ₀, 0)` tem `F i > 0` em todo `i`), todo
  contrato ótimo é linear. [verificado com `lake build`]
- A separação em `ℝ²` do texto principal foi trocada por `exists_slope`, viabilidade linear em
  uma variável: se `e i > 0 ⇒ e i ≤ d i` e `d k > 0 > d i ⇒ d k e i ≤ d i e k`, existe
  `α ∈ [0,1]` com `e ≤ α d`. Aqui `e = w - u₀` e `d = y - u₀ - V`; as duas hipóteses saem do
  Lema 2.1 em massas pontuais e misturas de dois pontos (`two_point`). [verificado com
  `lake build`]
- Conclusão: com `β = u₀ - α (u₀ + V) ≥ w(0) ≥ 0` e `D = E_{F₀}[α y + β - w] ≥ 0`, a cota
  (2.1) para `α y` e a otimalidade de `w` dão `(1 - α) D + α β ≤ 0` (`intercept_eq_zero`),
  logo `β = 0` e `D = 0`; o suporte completo de `F₀` dá `w = α y`. O caso `w ≤ u₀` em todo
  ponto dá `w = 0` ou contradiz a otimalidade via contrato zero. [verificado com `lake build`]
- `Example.lean`: segundo exemplo, `A₀ = {(uniforme em {0,1}, 1/8)}`, satisfaz não
  trivialidade e suporte completo (`exSetup₂_optimal_is_linear`). O primeiro exemplo não tem
  suporte completo. [verificado com `lake build`]
- `Checks.lean`: todos os resultados, inclusive a segunda parte, dependem só de `propext`,
  `Classical.choice` e `Quot.sound`. [verificado com `lake env lean CarrollProofs/Checks.lean`]

## 2026-12-17 — Lemas 2.1 e 2.2 e participação ótima

- `Linear.lean`: a cota superior de contratos lineares virou `VP_lin_le_formula`, e
  `VP_lin_eq` dá a fórmula exata `V_P(α y) = max(0, (1-α) V_A(α y|A₀)/α)` para `α ∈ (0,1]`.
  `one_sub_mul_VA₀_div_eq` é a segunda igualdade de (2.1). `lemma_2_2` é o enunciado do
  artigo (`α > 0`, `V_P(α y) > 0`), sem a hipótese `V_P(α y) ≥ V_P(0)`, que não é necessária.
  `VP_lin_zero_eq`: `V_P(0)` é o maior `E_F[y]` entre as ações conhecidas sem custo, e `0` se
  não há nenhuma. [verificado com `lake build`]
- `Theorem.lean :: optimal_share`: se `(F*, c*)` maximiza `φ` em `A₀` e `c* ≤ E_{F*}[y]`, a
  participação `α* = √c*/√E_{F*}[y]` é ótima entre todos os contratos e garante
  `(√E_{F*}[y] - √c*)²`. Com vários maximizadores, cada um dá uma participação ótima.
  [verificado com `lake build`]
- `Characterization.lean :: lemma_2_1`: para `w ≠ 0` com `V_P(w) ≥ V_P(0)`, `V_P(w)` é o mínimo
  (`IsLeast`) de `E_F[y - w]` sobre `F ∈ Δ(Y)` com `E_F[w] ≥ V_A(w|A₀)`. A existência do
  mínimo usa a compacidade do simplexo. O caso `E_F[w] = V_A(w|A₀)` mistura `F` com um ponto
  que paga mais que `V_A(w|A₀)` e passa ao limite `ε → 0` (`le_of_forall_mix`).
  `lemma_2_1_eq`: se `V_P(w) > 0`, todo minimizador tem `E_F[w] = V_A(w|A₀)`.
  [verificado com `lake build`]
- `Checks.lean`: os 23 resultados listados dependem só de `propext`, `Classical.choice` e
  `Quot.sound`. [verificado com `lake env lean CarrollProofs/Checks.lean`]

## 2026-12-18 — Numeração da versão publicada (AER)

- Conferida a versão publicada, *American Economic Review* 105(2), 536–563, DOI
  10.1257/aer.20131159. O conteúdo coincide com a versão de trabalho; a numeração muda:
  (2.1) → eq. (3); Lema 2.1 → Lema 1; Lema 2.2 → Lema 2; Teorema 2.3, parte 1 → Teorema 1;
  Teorema 2.3, parte 2 → Corolário 1; (2.11) → eq. (12); Apêndice A (prova de Maestri) →
  Apêndice C; Seção 3 → Seção II. Os Lemas 3 a 6 da AER são a prova pela reta de suporte, que
  não seguimos. [lido no artigo]
- Os Lemas 1 e 2 da AER pedem contrato "elegível" (`V_P(w) ≥ V_P(0)` e `V_P(w) > 0`). Nossas
  versões pedem menos: `lemma_2_1` só `V_P(w) ≥ V_P(0)` (a igualdade pede `V_P(w) > 0`), e
  `lemma_2_2` só `V_P(α y) > 0`. [verificado com `lake build`]
- O Apêndice C da AER diz que, pela prova de Maestri, o Corolário 1 "parece exigir mais
  trabalho". `optimal_is_linear` faz esse trabalho no caso finito sem a reta de suporte.
  [lido no artigo]
- A Seção I.D da AER diz que outras regras de desempate podem fazer o ótimo não existir. Exemplo
  com desempate adverso: `Y = {0, 1}`, `A₀ = {(δ₁, 0)}`; `α y` garante `1 - α` e o contrato zero
  garante `0`, então o supremo `1` não é atingido. Não formalizado. [hipótese]

## Fora do escopo

- `Y` compacto qualquer e `A₀` compacto qualquer (distribuições de Borel, topologia fraca,
  contratos contínuos); extensões da Seção 3; Apêndices B a D.
