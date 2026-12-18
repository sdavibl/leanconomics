# H79-P3 — o resíduo `aux_gen_ce_integrable_residual_unconfined`

Nota de trabalho do branch `holmstrom-p3`. Status de cada afirmação entre colchetes:

- **[Lean]**: provado e compilado;
- **[código]**: lido no código da referência;
- **[papel]**: conta feita à mão, ainda sem verificação mecânica.

## 1. Onde está o `sorry` [código, 18/12 09:47]

O P3 da referência (`SignalModel.valuable_iff_informative`, `ValueOfInformation.lean`) tem duas
direções.

- **"Informativo ⇒ tem valor":** `aux_gen_dominates_of_informative`, sem `sorry`.
- **"Não informativo ⇒ sem valor":** `aux_gen_not_dominates_of_noninformative`. Dado `(σ, a')` que
  domina `(s, a)`:
  1. `aux_gen_ce_rule` constrói a regra de equivalente-certeza `t(x)`, com
     `U(t(x)) = E[U(σ(x, y)) | x]`. Ela dá ao agente a mesma utilidade esperada em toda ação,
     porque `y` não é informativo.
  2. `aux_gen_ce_principal` dá `L ≤ G(x − t)` com `∫ L f_{a'} = EU_principal(σ, a')`. O principal
     ganha pelo menos o mesmo, ponto a ponto, por Jensen e pela aversão ao risco do agente.
  3. Se `G(x − t)·f_{a'}` é integrável, `(t, a')` é viável e contradiz o second-best.

O passo 3 é `aux_gen_ce_integrable`, e a referência o divide em casos:

| Caso | Como fecha |
|---|---|
| `G(x − c)·f_{a'}` integrável (cauda leve em `a'`) | `aux_gen_G_rule_integrable_of_top` |
| `U'` limitada inferiormente por `u₀ > 0` | `aux_gen_G_c_integrable_of_marginal_utility_bddBelow` (contradição) |
| `U` limitada e subnível `{V ≤ U_b − EU_t(a')}` compacto | `…_of_secondBest_bounded` |
| `A` compacto e `U(d + x)·f_{sup A}` integrável | `…_of_secondBest_compact` |
| ações distantes contidas ou com folga (`hcase5`) | `…_confined`, `…_gap` |
| implementação pesada contida ou dissuadida (`h7`, `h7'`) | `aux_gen_false_of_…_heavy_implementation` |
| **o resto** | **`sorry`** |

## 2. P3 corrigido [Lean, 18/12 09:47]

`HolmstromProofs/H79P3.lean`, `valuable_iff_informative_of_topLight`: as hipóteses da referência
mais `PrincipalTopLight` (`G(x − c)·f_b` integrável em toda ação). A prova é a primeira linha da
tabela. A versão com payoff limitado é `valuable_iff_informative_of_boundedPayoff`. Nenhuma das duas
passa pelo resíduo (`Checks.lean`).

## 3. A regra de equivalente-certeza pode perder a integrabilidade [papel, 09:49]

O resíduo **não** pode ser provado só com as propriedades ponto a ponto de `t`. Exemplo:

- **Sinal e densidade:** `y` uniforme em `[0, 1]`, independente da ação (não informativo). Em `a'`,
  `x` tem densidade `φ(x) ~ x⁻²` no infinito.
- **Utilidades e piso:** `U(w) = ln w`, com `c > 0`; `G(z) = z`.
- **Loteria:** `σ(x, y) = c` se `y < p(x)`, e `σ(x, y) = d + x` caso contrário, com
  `p(x) = 1/(ln x)²` para `x` grande.

Contas:

- **Sob `σ`, o principal é integrável:** `E[x − σ | x] = −d(1 − p) + p(x − c)`, e
  `∫ p x φ ~ ∫ dx / (x (ln x)²) < ∞`.
- **Cauda pesada, como no resíduo:** `∫ (x − c) φ = ∞`, o que é `htop`.
- **A regra `t` sai do lugar:** `ln t = (1 − p) ln(d + x) + p ln c`. Então
  `t ≈ (d + x)(1 − 1/ln x)` e `x − t ≈ x / ln x`.
- **Sob `t`, o principal não é integrável:** `∫ (x / ln x) x⁻² dx = ∫ dx / (x ln x) = ∞`.

**Leitura:** a loteria sobre `y` deixa o principal com utilidade esperada finita, e a sua versão
determinística `t`, que é melhor para o principal, tem utilidade esperada `+∞`. Ela deixa de ser um
contrato admissível porque a classe exige integrabilidade.

**Consequência:** sob as hipóteses do resíduo (`hsb`, `hdom`, `hni`), a conclusão "integrável" só
pode vir de uma **contradição** com a otimalidade do second-best. Ou seja:

- se P3 vale nesse ramo, as hipóteses do resíduo são incompatíveis e o lemma vale por vacuidade;
- se P3 falha nesse ramo, existe um sinal **não informativo com valor**, ou seja, um contraexemplo
  ao próprio P3 formalizado.

## 4. Plano de ataque [papel, 09:49]

**(a) Contradição por truncamento com bônus no meio.** Construir contratos `t_n` sobre o payoff,
viáveis, com valor para o principal maior que o do second-best:

- `t_n = t` em `x ≤ n`, onde o principal acumula `∫_{x ≤ n} G(x − t) f_{a'} → ∞`;
- no topo (`x > n`), pagar mais ao agente, para que o principal fique integrável;
- um bônus `β` num conjunto intermediário `M` (com `P_{a'}(M) > P_b(M)` nas ações perigosas), para
  restaurar o IC em `a'`. Isso custa `β P_{a'}(M)`, um valor finito.

**Ponto duro:** o ganho do agente com o ajuste no topo, `Δ_n(b) = ∫_{x>n} (U(t_n) − U(t)) f_b`, nas
ações distantes. A negação de `hcase5` diz exatamente que, dando tudo no topo, as ações distantes
ficam tão boas quanto `a'`, a menos de qualquer `δ`.

- No exemplo da seção 3 (`ln`), `Δ_n(b) ≤ ~1/ln n` uniformemente em `b`, e o bônus resolve.
- O perigo é uma utilidade ilimitada com ações distantes de cauda muito mais pesada que a de `a'`.

**(b) Configuração candidata a contraexemplo**, por analogia com o R1:

- as ações distantes convergem para uma distribuição-limite `f_∞` com cauda bem mais pesada que
  `f_{a'}`;
- a utilidade do agente é ilimitada e o custo `V` é limitado;
- o IC "no infinito" está ativo, isto é, `sup_{b distante} EU_t(b) = EU_t(a')`.

Nesse caso, qualquer ajuste que torne o principal integrável em `a'` pode tornar as ações distantes
estritamente melhores, e o bônus intermediário pode não bastar se `f_∞` e `f_{a'}` derem quase a
mesma massa ao meio.

**Próximos passos:**

1. Formalizar a conta da seção 3 em Lean, como lema auxiliar: a regra de equivalente-certeza não
   preserva a integrabilidade.
2. Testar numericamente a configuração (b) com um modelo de poucos resultados mais uma cauda, como
   foi feito com o R1.
3. Se o teste falhar em achar um contraexemplo, provar (a) sob a condição mais fraca que o teste
   sugerir.
