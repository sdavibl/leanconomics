# leanconomics
Apenas um repositório de testes para tentar achar alguma descoberta em Economia para Lean

## Carroll (2015), *Robustness and Linear Contracts* (branch `carroll-2015`)

Formalização do Teorema 2.3 de Carroll (2015), *American Economic Review* 105(2), 536–563, nas
suas duas partes, na versão com espaço de resultados finito. A numeração segue a versão de
trabalho de dezembro de 2012 (Seção 2 e Apêndice A). O enunciado é:

1. existe um contrato linear `w(y) = α y` que maximiza a garantia *maxmin* do principal entre
   todos os contratos com responsabilidade limitada;
2. sob a condição de suporte completo em `A₀`, todo contrato que maximiza a garantia é linear.

Também estão formalizados os Lemas 2.1 (garantia como um mínimo) e 2.2 (garantia exata de um
contrato linear) e a participação ótima explícita de (2.11). Ficam fora o caso com `Y` e `A₀`
compactos quaisquer, as extensões da Seção 3 e os Apêndices B a D.

A versão publicada na AER (DOI 10.1257/aer.20131159) tem o mesmo conteúdo com outra numeração:

| Versão de trabalho (2012) | AER (2015) | Lean |
|---|---|---|
| cota (2.1) | eq. (3) | `le_VP_lin` |
| Lema 2.1 | Lema 1 | `lemma_2_1`, `lemma_2_1_eq` |
| Lema 2.2 | Lema 2 | `lemma_2_2`, `VP_lin_eq`, `VP_lin_zero_eq` |
| Teorema 2.3, parte 1 | Teorema 1 | `exists_optimal_linear` |
| Teorema 2.3, parte 2 | Corolário 1 | `optimal_is_linear` |
| fórmula (2.11) | eq. (12) | `optimal_share` |
| Apêndice A (prova de Maestri) | Apêndice C | `exists_linear_ge` |
| Seção 3 | Seção II | fora do escopo |

- O modelo segue a Seção 2.2. `Y` é finito, com `min Y = 0`. Uma ação é um par `(F, c)` com
  `F ∈ Δ(Y)` e `c ≥ 0`. As tecnologias são compactas e contêm o conjunto finito e não vazio
  `A₀` das ações conhecidas. O agente desempata a favor do principal.
- A primeira parte segue a prova alternativa do Apêndice A, que não usa separação de
  hiperplanos.
- A segunda parte substitui a separação em `ℝ²` do texto principal por um argumento de
  viabilidade em uma variável (`exists_slope`). O Lema 2.1, aplicado a massas pontuais e a
  misturas de dois pontos, dá uma reta `w(y) - u₀ ≤ α (y - u₀ - V)`. A cota (2.1) e a
  otimalidade de `w` forçam o intercepto a ser `0`, e o suporte completo força `w = α y`.
- A hipótese de não trivialidade não é usada na existência do contrato ótimo. Ela garante que
  a garantia ótima é positiva (`optimal_guarantee_pos`) e é usada na unicidade.
- O projeto depende do Mathlib `v4.31.0`, trazido por transitividade de
  [`formal-economics`](https://github.com/formal-economics/formal-economics), clonado como
  pasta irmã (`../formal-economics`). Nada nele é usado além do Mathlib.
- O registro cronológico está em [PROGRESSO.md](PROGRESSO.md).

### Estrutura

| Arquivo | Conteúdo |
|---|---|
| `lean-toolchain` | `leanprover/lean4:v4.31.0` |
| `lakefile.toml` | pacote `leanconomics`, biblioteca `CarrollProofs`, requer `FormalEconomics` em `../formal-economics` |
| `CarrollProofs.lean` | raiz da biblioteca |
| `CarrollProofs/Model.lean` | ações, tecnologias, contratos, `V_P(w|A)` com desempate a favor do principal, garantia `V_P`, esperanças e misturas |
| `CarrollProofs/Choice.lean` | o agente tem ação ótima em tecnologia compacta; cotas para `V_P` via `A₀` e `A₀ ∪ {a}` |
| `CarrollProofs/Compare.lean` | Apêndice A: todo contrato é superado (fracamente) por um contrato linear (`exists_linear_ge`) |
| `CarrollProofs/Linear.lean` | cota inferior (2.1); Lema 2.2, fórmula exata `V_P(α y) = max(0, (1-α) V_A(α y|A₀)/α)` (`VP_lin_eq`, `lemma_2_2`) e o contrato zero (`VP_lin_zero_eq`); cota superior `V_P(α y) ≤ M`, com `M` o máximo de (2.11) sobre `A₀` |
| `CarrollProofs/Theorem.lean` | Teorema 2.3, primeira parte (`exists_optimal_linear`, `optimal_guarantee_pos`); participação ótima explícita `α* = √c*/√E*` de (2.11) (`optimal_share`) |
| `CarrollProofs/Characterization.lean` | Lema 2.1: `V_P(w)` é o mínimo de `E_F[y - w]` sob `E_F[w] ≥ V_A(w|A₀)` (`lemma_2_1`), com igualdade no minimizador quando `V_P(w) > 0` (`lemma_2_1_eq`) |
| `CarrollProofs/Uniqueness.lean` | Teorema 2.3, segunda parte (`optimal_is_linear`): com não trivialidade e suporte completo, todo contrato ótimo é linear |
| `CarrollProofs/Example.lean` | exemplo `Y = {0, 1}`, `A₀ = {(δ₁, 1/4)}`: participação ótima `1/2`, garantia `1/4`; exemplo com suporte completo, `A₀ = {(uniforme, 1/8)}`, onde vale a unicidade |
| `CarrollProofs/Checks.lean` | `#print axioms` dos resultados; fora da biblioteca |

### Como verificar

```
lake build
lake env lean CarrollProofs/Checks.lean
```

Todos os resultados listados em `Checks.lean` dependem só de `propext`, `Classical.choice` e
`Quot.sound`. Não há `sorry`.
