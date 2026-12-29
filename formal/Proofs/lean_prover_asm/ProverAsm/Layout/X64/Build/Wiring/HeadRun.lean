module

public import ProverAsm.Layout.X64.Build.Wiring.Head
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: the one list, the run (4234 to 4352)
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState} {bA bB bC : BitVec 64 × Nat} {a b c : List UInt8}

/-- The sources of the one list. -/
def srcAll : List Nat := srcPush ++ srcPull ++ srcCount

/-- The ghosts of the three lists. -/
structure Heads (bA bB bC : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop where
  capA : g 30 = BitVec.ofNat 64 bA.2
  ptrA : g 31 = bA.1
  capB : g 32 = BitVec.ofNat 64 bB.2
  ptrB : g 33 = bB.1
  capC : g 34 = BitVec.ofNat 64 bC.2
  ptrC : g 35 = bC.1

/-- **The three copies** (4271 to 4333), after a `malloc` that did not fail. -/
theorem copies_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (hcpy : MemcpySpec Sr)
    (hL : ListsAt σ0 m0 bA bB bC a b c) (hH : Heads bA bB bC g) (hA : Atc k m0 k1 g st) (hne : g 36 ≠ 0)
    (hR : Run rt S σ0 m0 [] [(g 36, 16 * nAll)] [] σ st.data) :
    Eventually (step1 Host.exe) (fun st' => Atc k m0 k4 g st' ∧
      Run rt S σ0 m0 [] [(g 36, 16 * nAll)] [(g 36, a ++ b ++ c)] σ st'.data) st := by
  have la : a.length = 16 * nPush := by rw [hL.entA.1, src_len.1]
  have lb : b.length = 16 * nPull := by rw [hL.entB.1, src_len.2.1]
  have lc : c.length = 16 * nCount := by rw [hL.entC.1, src_len.2.2]
  refine hA.walk hp w1 ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨_, hc, _⟩ => ?_, trivial⟩
  swap
  · have := hc.1
    dsimp only at this
    rw [show ∀ b : SBool, (SBool.not b).eval (k1.envAt k g st.data) = !b.eval _ from fun _ => rfl, test_eval] at this
    exact absurd (by simpa using this) hne
  have e1 : g 36 = g 36 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  refine (copy_old (B := k2) ⟨hA, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ h0 hS hcpy hR hL.liveA la
    (by decide) hL.lenA hL.txtA (o := 0) (txt' := [(g 36 + BitVec.ofNat 64 0, a)]) rfl e1 rfl hH.ptrA rfl (by decide)
    fun t ht => .inl (List.mem_singleton.mp ht)).bind fun st2 ⟨hA2, hR2⟩ => ?_
  refine hA2.walk hp w2 ⟨rfl, trivial⟩ ⟨fun st3 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (copy_old (B := k3) ⟨hA2, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ h0 hS hcpy hR2 hL.liveB lb
    (by decide) hL.lenB hL.txtB (o := 16 * nPush)
    (txt' := [(g 36 + BitVec.ofNat 64 (16 * nPush), b), (g 36 + BitVec.ofNat 64 0, a)]) rfl (add64 _ _) rfl hH.ptrB rfl
    (by decide) fun t ht => ?_).bind fun st4 ⟨hA4, hR4⟩ => ?_
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp ht
      exact .inr ⟨List.mem_cons_self, 0, rfl, by dsimp only; rw [la]; decide⟩
  refine hA4.walk hp w3 ⟨rfl, trivial⟩ ⟨fun st5 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (copy_old (B := k4) ⟨hA4, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ h0 hS hcpy hR4 hL.liveC lc
    (by decide) hL.lenC' hL.txtC (o := 16 * (nPush + nPull))
    (txt' := [(g 36 + BitVec.ofNat 64 (16 * (nPush + nPull)), c), (g 36 + BitVec.ofNat 64 (16 * nPush), b),
      (g 36 + BitVec.ofNat 64 0, a)]) rfl (add64 _ _) rfl hH.ptrC rfl (by decide) fun t ht => ?_).mono
      fun st6 ⟨hA6, hR6⟩ => ⟨hA6, ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl rfl
    · refine .inr ⟨ht, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨16 * nPush, rfl, by dsimp only; rw [lb]; decide⟩
      · exact ⟨0, rfl, by dsimp only; rw [la]; decide⟩
  · refine hR6.retxt h0 fun t ht => ?_
    obtain rfl := List.mem_singleton.mp ht
    refine ⟨⟨_, List.mem_cons_self, TxtIn.self _ _ ?_⟩, ?_⟩
    · rw [List.length_append, List.length_append, la, lb, lc]
      decide
    · have ta := (hR6.heap.txt (g 36 + BitVec.ofNat 64 0, a) (by simp)).2
      have tb := (hR6.heap.txt (g 36 + BitVec.ofNat 64 (16 * nPush), b) (by simp)).2
      have tc := (hR6.heap.txt (g 36 + BitVec.ofNat 64 (16 * (nPush + nPull)), c) (by simp)).2
      dsimp only at ta tb tc ⊢
      rw [BitVec.add_zero] at ta
      refine bytesAt_append (bytesAt_append ta (by rw [la]; exact tb)) ?_
      rw [List.length_append, la, lb, ← Nat.mul_add]
      exact tc

/-- **The three `free`s** (4333 to 4352). -/
theorem frees_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr)
    (hL : ListsAt σ0 m0 bA bB bC a b c) (hH : Heads bA bB bC g) (hA : Atc k m0 k4 g st)
    {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} (hR : Run rt S σ0 m0 [] new txt σ st.data) :
    Eventually (step1 Host.exe) (fun st' => Atc k m0 k7 g st' ∧
      ∃ σ', Run rt S σ0 m0 [(bC.1, 16 * bC.2), (bB.1, 16 * bB.2), (bA.1, 16 * bA.2)] new txt σ' st'.data) st := by
  have some_cap : ∀ {p : BitVec 64} {n j : Nat}, (p, 16 * n) ∈ σ0.live → 0 < n → g j = BitVec.ofNat 64 n →
      ∀ {env : Env}, env.vars j = g j → (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = false :=
    fun hlv hn hg env he => by
      rw [zero_eval, he, hg, decide_eq_false_iff_not]
      intro h
      have := live_cap h0 hlv
      have := ofNat_inj (by omega) (by decide) h
      omega
  have dA := some_cap hL.liveA (Nat.lt_of_lt_of_le (by decide) hL.lenA) hH.capA
  have dB := some_cap hL.liveB (Nat.lt_of_lt_of_le (by decide) hL.lenB) hH.capB
  have dC := some_cap hL.liveC (Nat.lt_of_lt_of_le (by decide) hL.lenC') hH.capC
  refine hA.walk hp w4 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, hc, _⟩ => absurd (hc.1.symm.trans (dA rfl)) (by decide),
    fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (free_old (b := (bA.1, 16 * bA.2)) (B := k5) ⟨hA, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ h0 hS
    hfree hR rfl hH.ptrA hL.liveA List.not_mem_nil).bind fun st2 ⟨hA2, σ2, hR2⟩ => ?_
  refine hA2.walk hp w5 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, hc, _⟩ => absurd (hc.1.symm.trans (dB rfl)) (by decide),
    fun st3 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (free_old (b := (bB.1, 16 * bB.2)) (B := k6) ⟨hA2, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ h0 hS
    hfree hR2 rfl hH.ptrB hL.liveB (fun h => hL.neAB (List.mem_singleton.mp h).symm)).bind
      fun st4 ⟨hA4, σ4, hR4⟩ => ?_
  refine hA4.walk hp w6 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, hc, _⟩ => absurd (hc.1.symm.trans (dC rfl)) (by decide),
    fun st5 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine free_old (b := (bC.1, 16 * bC.2)) (B := k7) ⟨hA4, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩ h0 hS
    hfree hR4 rfl hH.ptrC hL.liveC fun h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.elim (fun h => hL.neBC h.symm) fun h => hL.neAC h.symm

/-- **4234 to 4352**: the one list of the 167 entries is in a new block, the three lists' blocks are taken back; or an
allocation failed. -/
theorem head_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hrod : RodOk m0) (hS : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hL : ListsAt σ0 m0 bA bB bC a b c) :
    Eventually (step1 Host.exe) (fun st' => AllocStop st' ∨ ∃ g all, Atc k m0 k7 g st' ∧ g 36 ≠ 0 ∧
      Entries all srcAll ∧ ∃ σ', Run rt S σ0 m0 [(bC.1, 16 * bC.2), (bB.1, 16 * bB.2), (bA.1, 16 * bA.2)]
        [(g 36, 16 * nAll)] [(g 36, all)] σ' st'.data) ⟨m0, Host.addrOf (k + 4234)⟩ := by
  have hA := k0_at (k := k) h0 hrod (by omega) hL
  refine hA.walk hp w0 ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨_, hc, _⟩ => ?_, trivial⟩
  swap
  · have := hc.1
    dsimp only at this
    rw [fits_eval] at this
    cases this
  refine (malloc_call (j := 36) (n := 16 * nAll) (B := k1) ⟨hA, rfl, rfl, hm, hpc, rfl, by decide +kernel, rfl, rfl⟩
    (fun _ h => absurd h List.not_mem_nil) h0 hS hmal (Run.start h0) rfl (by decide) (by decide)).bind
      fun st2 ⟨g', hA2, hg, σ2, hq⟩ => ?_
  rcases hq with ⟨hz, hR⟩ | ⟨hne, -, -, hR⟩
  · refine hA2.walk hp w1 ⟨rfl, trivial, trivial⟩ ⟨fun st3 ⟨_, hc, _⟩ => ?_, fun st3 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · have := hc.1
      dsimp only at this
      rw [show ∀ b : SBool, (SBool.not b).eval (k1.envAt k g' st2.data) = !b.eval _ from fun _ => rfl, test_eval,
        show (k1.envAt k g' st2.data).vars 36 = g' 36 from rfl, hz] at this
      exact absurd this (by decide)
    · have hR3 := hR.leafF h0 (by omega) hA2 rfl hm (by decide +kernel)
      exact (stop_run (rs := []) hp h0 (by omega) hA2 ⟨rfl, rfl, rfl, rfl, rfl⟩ hm hpc hR3 (lim := limF)
        (by decide +kernel) s4261 rfl).mono fun _ h => .inl h
  · have hH : Heads bA bB bC g' := by
      constructor <;> rw [hg _ (by decide)] <;> rfl
    refine (copies_run hp h0 hS hcpy hL hH hA2 hne hR).bind fun st3 ⟨hA3, hR3⟩ => ?_
    exact (frees_run hp h0 hS hfree hL hH hA3 hR3).mono fun st4 ⟨hA4, hR4⟩ =>
      .inr ⟨g', _, hA4, hne, (hL.entA.append hL.entB).append hL.entC, hR4⟩

end

end

#guard_axioms head_run

end ProverAsm.Layout.X64.Wiring
