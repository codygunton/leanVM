module

public import ProverX64V3Clmul.Shim.C12.ReadyDispatchStatement

/-!
# C12.10: the ready dispatch head selects its cut

`head_ends` gives the inline path with its reason, `T % 2 ^ 64 < 2`; with `2 ≤ T` the pool's array does not wrap
(`PoolAt.array`), so `T < 2 ^ 64` and the reason is `T < 2`. The pool path is `pool_drain` from `AtPool`, which holds
`2 ≤ n` and `2 ≤ T`.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

public section

theorem readyDispatchSelection_holds [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k : Nat) (c : DispCtx) (n Sd Sw : Nat) :
    readyDispatchSelection D k c n Sd Sw := by
  intro hp hSd hSw hwake lines σ st hh
  refine Eventually.bind (head_ends D.H hp hh) fun s1 h1 ↦ ?_
  rcases h1 with ⟨hi, hr⟩ | hpl
  · refine .done _ (.inr ⟨?_, hi⟩)
    rcases hr with hn | hT
    · exact .inl hn
    · by_cases h2 : 2 ≤ c.X.T
      · exfalso
        have hpa := (hh.inv.pool h2).pool
        have h24 : 24 * c.X.T < 2 ^ 64 := ProverX64V3Clmul.Runtime.mul24_lt (by
          have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2
          unfold NoWrap workerBytes at this
          omega)
        rw [Nat.mod_eq_of_lt (by omega)] at hT
        omega
      · exact .inr (by omega)
  · exact (pool_drain D hp hh hSd hSw hwake hpl).mono fun _ h ↦ .inl ⟨hpl.n2, hpl.T2, h.1⟩

end

end ProverFVDraft.Runtime
