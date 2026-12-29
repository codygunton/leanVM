module

public import ProverAsm.Whir.X64.Ring.PrefixStart
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `open_batch_mixed_whir_stacked`'s prefix, run

From the function's entry to the ring switch's start (directive 86), or to a panic's call: the entry's walk to the
point claims' loop (`entry_step`), the loop's head (`head_step`) and body (`body_step`), the loop over the claims
(`loop_run`), and the whole prefix (`prefix_run`), whose end gives `OpenRingFrame`.

At the loop's head `j` claims are checked (`PL`): R11 (ghost 32) is `56` times the claims left, R9 (ghost 31) claim
`j`. In the body (`PB`) claim `j` exists, its first 32 bytes region 5.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

@[expose] public section

/-- **At the loop's head**, `j` claims checked. -/
def PL (a : OpenArgs) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pfr a m0 g d ∧ j ≤ a.rest.length ∧ (g 32).toNat = 56 * (a.rest.length - j) ∧
    g 31 = a.claims + BitVec.ofNat 64 (56 * j)

/-- **In the loop's body**, claim `j` being checked. -/
def PB (a : OpenArgs) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pfr a m0 g d ∧ j < a.rest.length ∧ (g 32).toNat = 56 * (a.rest.length - j) ∧
    g 31 = a.claims + BitVec.ofNat 64 (56 * j)

/-- **Claim `j`'s first 32 bytes**, from `OpenPre`: data memory, not wrapping, apart from the prefix's frame. -/
theorem claim_region [Kraken.Labels] {rt : Runtime} {S0 : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64}
    {sc : Scratches} {a : OpenArgs} {m0 : MachineData} (h : OpenPre rt S0 σ T pool wp tb cell sc a m0)
    (hS : 18064 ≤ S0) {j : Nat} (hj : j < a.rest.length) :
    Mapped m0.dmem (a.claims + BitVec.ofNat 64 (56 * j)) 32 ∧ NoWrap (a.claims + BitVec.ofNat 64 (56 * j)) 32 ∧
      Apart (a.claims + BitVec.ofNat 64 (56 * j)) 32 (rspOf m0 - BitVec.ofNat 64 18064) 18072 := by
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨hreg, -⟩, -, -⟩ := h
  have hS0 := hRt.1.1
  have hrl := (rspOf m0).isLt
  have hmap := claim_mapped hcl (j := j) (by rw [List.length_map]; exact hj)
  obtain ⟨hnw, -⟩ := hcl
  unfold NoWrap at hnw
  rw [List.length_map] at hnw
  have hnw' : a.claims.toNat + 56 * a.rest.length ≤ 2 ^ 64 := hnw
  have ho : OffStack m0 S0 a.claims (stackClaimBytes * a.rest.length) :=
    (hreg _ (List.mem_append_left _ (List.mem_append_left _ (by simp [OpenArgs.regions])))).1
  have hap := ho.2
  unfold Apart at hap
  rw [Fragment.sub_toNat hS0] at hap
  have hap' : a.claims.toNat + 56 * a.rest.length ≤ (rspOf m0).toNat - S0 ∨
      (rspOf m0).toNat - S0 + (S0 + 8) ≤ a.claims.toNat := hap
  have e : (a.claims + BitVec.ofNat 64 (56 * j)).toNat = a.claims.toNat + 56 * j := toNat_addN (by omega)
  refine ⟨hmap, by unfold NoWrap; rw [e]; omega, ?_⟩
  unfold Apart
  rw [e, Fragment.sub_toNat (by omega)]
  omega

/-! ## The panics' calls -/

section
variable [Host] {k : Nat}

/-- **A panic's call** of the prefix: from a state at one of `pStops` whose 8 bytes below RSP are data memory, the
run is at a stop. -/
theorem pstop_site (hp : Placed code k) {d : Nat} (hd : d ∈ pStops) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [pStops, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact stop_call hp wStop3889 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop3895 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at a panic's call**, RSP 8 into the frame region. -/
theorem pstop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 18064 Out H A P g st)
    (h0 : A.rs[0]? = some (17, 18072)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ pStops) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (region0P hA h0 st.data) (by decide) hm hrsp (fun _ => pstop_site hp hd) hpc

end

/-! ## The run -/

section
variable [Host] {k : Nat} {rt : Runtime} {S0 : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64}
  {sc : Scratches} {a : OpenArgs} {m0 : MachineData}

/-- **The point claims' loop** from `j` claims checked to the ring switch's start, or a panic's call. -/
theorem loop_run (hp : Placed code k) (h : OpenPre rt S0 σ T pool wp tb cell sc a m0) (hS : 18064 ≤ S0) :
    ∀ n j, j + n = a.rest.length → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 pfsz (fun _ => False) (fun _ _ => False) pL (PL a m0 j) g st →
      Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 pfsz (fun _ => False) (fun _ _ => False) pE
        (Pfr a m0) g' st') ∨ AtStop st') st
  | n, j, hn, _, _, hA => (head_step hp h hS hA).bind fun _ h1 => match h1 with
    | .inl ⟨_, hB⟩ => match n, hn with
      | 0, hn => absurd hB.p.2.1 (by omega)
      | n + 1, hn => (body_step hp h hS hB).bind fun _ h2 => h2.elim
        (fun ⟨_, hL⟩ => loop_run hp h hS n (j + 1) (by omega) hL) fun hs => .done _ (.inr hs)
    | .inr (.inl hE) => .done _ (.inl hE)
    | .inr (.inr hs) => .done _ (.inr hs)
termination_by n => n

/-- **`open_batch_mixed_whir_stacked`'s prefix**: from `OpenPre` with at least the frame's bytes of stack, at the
function's address, the run reaches the ring switch's start (directive 86) with the prefix's frame facts, or a
panic's call. -/
theorem prefix_run (hp : Placed code k) (h : OpenPre rt S0 σ T pool wp tb cell sc a m0) (hS : 18064 ≤ S0)
    (h24 : (rspOf m0).toNat + 24 ≤ 2 ^ 64) :
    Eventually (step1 Host.exe)
      (fun st => (st.pc = Host.addrOf (k + 86) ∧ OpenRingFrame m0 st.data) ∨ AtStop st) ⟨m0, Host.addrOf k⟩ := by
  have hS' : 18064 ≤ (rspOf m0).toNat := Nat.le_trans hS h.1.1.1
  have hring : stackArg m0 2 = a.ring.toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : VecAt m0.dmem a.ring a.ringBufs.claims 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  exact (entry_step hp h hS h24).bind fun _ h1 => h1.elim
    (fun ⟨_, hL⟩ => (loop_run hp h hS a.rest.length 0 (Nat.zero_add _) hL).mono fun _ h2 => h2.imp
      (fun ⟨_, hE⟩ => ⟨hE.pc, frame_of_at hE hS' hring hv⟩) id)
    fun hs => .done _ (.inr hs)

end

end

end ProverAsm.Whir.X64.Ring
