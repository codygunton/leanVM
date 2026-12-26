module

public import ProverX64V3Clmul.Shim.ProveExec.G2.Cuts
public import ProverX64V3Clmul.Shim.ProveExec.G0.Regions
public import ProverX64V3Clmul.Shim.ProveExec.G0.Tail
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Transcript.X64Tier.AddRoot.Entry
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Keccak.X64.ScalarCut
public import ProverAsm.Runtime.X64.FinishGrow

/-!
# G2's cuts: what every step uses (B2.7)

Every cut of G2 has the regions `rs0` (the frame from ghost `17`, the program `18`, the public input `19`, the
constants `20` to `22`) and then its own, the bounds `bounds0` and the label regions `labs`. `RegsEnt`: the
program, the public input and the constants are the function's bytes (data memory at the entry, not outer memory),
`.LCPI325_2` 16-aligned. `regions_mk`: a cut's regions; `regions_ent`: they are the function's; `bounds0_of`: a
cut's alignment bounds hold at any environment with the same bases.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.ProveExec.G0 (Hyp)
open ProverAsm.Statement.TranscriptTier (Region Disjoint)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)

set_option linter.unusedSectionVars false

@[expose] public section

/-- A callee's stack of `n` bytes below the frame's base, and its return address. -/
def callStack (m0 : MachineData) (n : Nat) : Region := (base m0 - BitVec.ofNat 64 n, n + 8)

/-- **The return slot is apart from what is apart from a callee's stack**: a byte of the first 8 above the frame's
base is in no region that `Disjoint` puts apart from `callStack m0 n`. -/
theorem slot_off {m0 : MachineData} {n : Nat} (hb : n ≤ (base m0).toNat) (hlt : (base m0).toNat + 8 ≤ 2 ^ 64)
    {L : List Region} (hd : Disjoint (callStack m0 n :: L)) {q : Region} (hq : q ∈ L) {i : Nat} (hi : i < 8) :
    ¬InRange q.1 q.2 (base m0 + BitVec.ofNat 64 i) := by
  have hap : Apart (base m0 - BitVec.ofNat 64 n) (n + 8) q.1 q.2 := (List.pairwise_cons.mp hd.2).1 q hq
  have hnw : NoWrap q.1 q.2 := hd.1 q (List.mem_cons_of_mem _ hq)
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub hb] at hap
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Kraken.Labels]

/-- **The regions of G2's cuts past the frame are the function's**: the program (`216` bytes), the public input
(`48`), the constants (`16`, `8`, `8`); `.LCPI325_2` is 16-aligned. -/
def RegsEnt (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) :
    Prop :=
  (∀ q ∈ [(g 18, 216), (g 19, 48), (g 20, 16), (g 21, 8), (g 22, 8)], ∀ i < q.2,
    Ent σ0 S m0 fr (q.1 + BitVec.ofNat 64 i)) ∧ (g 20).toNat % 16 = 0

end

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- Ghost `17` is the frame's base. -/
theorem g17 {c : Cut2} (hA : At2 k m0 frameSize Out H c P g st) : g 17 = base m0 := by
  unfold base; rw [← hA.fixed.base]; bv_omega

/-- **A cut's regions**: `rs0`'s, then its own. -/
theorem regions_mk (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat) (extra : List (Nat × Nat))
    (aliases : List (Sym × Nat × Int)) (vregs : List (RegMm × List Sym)) (born ro : List Nat) (d : MachineData) :
    ((mk i regs ws ret extra aliases vregs born ro).envAt k g d).regions =
      (g 17, frameSize + 8) :: (g 18, 216) :: (g 19, 48) :: (g 20, 16) :: (g 21, 8) :: (g 22, 8) ::
        extra.map fun q ↦ (g q.1, q.2) := rfl

variable {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {fr : List (BitVec 64 × Nat)}

/-- **A byte on the call's stack** (the frame, a callee's stack) is data memory at the entry, not the runtime's, not
of `fr`, no GOT slot's. -/
theorem stack_facts (h : Hyp rt S Sc σ0 m0 fr) {a : BitVec 64} (ha : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬ProverAsm.Statement.Commit.X64.InRegions fr a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hown, -⟩ := id h.rt
  refine ⟨?_, hown a ha, h.frStack a ha⟩
  have hlo := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := rspOf m0) hS0
  unfold scratchRet at ha
  rw [inRange_iff (by rw [hlo]; omega), hlo] at ha
  obtain ⟨i, hi, he⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [hlo]; omega) (by rw [hlo]; omega)
  rw [he]
  exact hmap i hi

/-- **`RtAt` across writes on the call's stack.** -/
theorem rtAt_stack (h : Hyp rt S Sc σ0 m0 fr) {σ1 : RtState} {d d' : MachineData}
    (hrt : RtAt rt σ0 m0 fr σ1 d) {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W)
    (hk : Kept d.dmem d'.dmem) (hW : ∀ a, W a → scratchRet m0 S a) : RtAt rt σ0 m0 fr σ1 d' :=
  hrt.frame hso hk (fun a ha hf ↦ by
      obtain ⟨hm, ho, hfr⟩ := stack_facts h (hW a ha)
      rcases hf with hf | hf | hf
      · exact ho hf
      · unfold Unm at hf; rw [Option.isNone_iff_eq_none.mp hf] at hm; cases hm
      · exact hfr hf)
    (fun l hl i hi ha ↦ h.rt.2.2.2.2.2 l hl i hi (hW _ ha))

/-- **Writes on the call's stack leave the hole alone.** -/
theorem holeKept_stack (h : Hyp rt S Sc σ0 m0 fr) {d d' : MachineData} (hk : Kept m0.dmem d.dmem)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → scratchRet m0 S a) :
    HoleKept d d' :=
  HoleKept.of_sameOutside hso fun a ha ↦ hk a (stack_facts h (hW a ha)).1

/-- **The regions of a cut with no region of its own are the function's.** -/
theorem regions_ent (h : Hyp rt S Sc σ0 m0 fr) (hr : RegsEnt σ0 S m0 fr g) (h17 : g 17 = base m0)
    {env : Env} (he : env.regions = (g 17, frameSize + 8) :: (g 18, 216) :: (g 19, 48) :: (g 20, 16) ::
      (g 21, 8) :: (g 22, 8) :: [])
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) :
    ∀ i < n, Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) := by
  rw [he] at hb
  have hq : (b, n) = (base m0, frameSize + 8) ∨
      (b, n) ∈ [(g 18, 216), (g 19, 48), (g 20, 16), (g 21, 8), (g 22, 8)] := by
    rcases r with _ | r
    · left
      rw [← h17]
      exact (Option.some.inj hb).symm
    · right
      exact List.mem_of_getElem? hb
  rcases hq with hq | hq
  · rw [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact fun i hi ↦ ent_frame h.rt h.hS0 h.frStack hi
  · exact hr.1 _ hq

/-- **The alignment bounds `bounds0`** hold at an environment with the frame's base and `.LCPI325_2`'s address of
the cut's. -/
theorem bounds0_of {A : Cut2} (hA : At2 k m0 frameSize Out H A P g st) (hAb : A.bounds = bounds0) {env : Env}
    (h0 : env.base 0 = (A.envAt k g st.data).base 0) (h3 : env.base 3 = (A.envAt k g st.data).base 3) :
    ∀ q ∈ bounds0, (q.1.eval env).toNat < q.2 := by
  intro q hq
  have hA' : ∀ x n, (x, n) ∈ bounds0 → (x.eval (A.envAt k g st.data)).toNat < n := fun x n hx ↦
    hA.m.bounds x n (by show (x, n) ∈ A.bounds; rw [hAb]; exact hx)
  have hq' := hA' q.1 q.2 hq
  simp only [bounds0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp only [alignFactAt, Sym.eval] at hq' ⊢
    rwa [h0]
  · simp only [alignFact, Sym.eval] at hq' ⊢
    rwa [h3]

end

end

end ProverX64V3Clmul.Shim.ProveExec.G2
