module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Frame
public import ProverX64V3Clmul.Execute.LoopEnv
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: the walks' environments

The walks start from the cuts of `Input/Cuts.lean` with the ghosts `gI R la elA`: the frame from
`R - 8` (ghost 17), `keccak_steps`' 24 bytes at `la` (18), the new element at `elA` (19).

- `match_frame`, `wf_frame`: a cut over the frame alone (`cIn`, `cE`, `cG`), RSP `R`;
- `match_res`, `wf_res`: `cRes`, `keccak_steps`' address at `1328(%rsp)`;
- `match_push`, `wf_push`: `cPush`, the new element where `laneElA` points;
- `frame_load`: a load from the frame is the word there;
- `frame_writes`: a leaf whose writes lie in region `0`'s ranges `lim` changes only `FrOff`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)

@[expose] public section

/-- The walks' ghosts: the frame's base `R - 8` (17), `keccak_steps` (18), the new element (19). -/
def gI (R la elA : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then R - 8#64 else if j = 18 then la else if j = 19 then elA else 0

end

public section

variable {R la elA : BitVec 64} {d : MachineData} {ret : BitVec 64}

theorem env_regions (X : Cut2) :
    (X.env (gI R la elA) d ret).regions = X.rs.map fun p ↦ (gI R la elA p.1, p.2) := rfl

/-- The frame's region. -/
theorem reg0 [Kraken.Labels] {X : Cut2} (hX : X.rs.head? = some frameR) :
    (X.env (gI R la elA) d ret).regions[0]? = some (R - 8#64, 2808) := by
  rw [env_regions, List.getElem?_map, ← List.head?_eq_getElem?, hX]; rfl

/-- The frame's base. -/
theorem base0 [Kraken.Labels] {X : Cut2} (hX : X.rs.head? = some frameR) :
    (X.env (gI R la elA) d ret).base 0 = R - 8#64 :=
  Env.base_eq (reg0 hX)

/-- `R + o` from region `0`'s `o + 8`. -/
theorem ptr0_eval [Kraken.Labels] {X : Cut2} (hX : X.rs.head? = some frameR) (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (X.env (gI R la elA) d ret) = R + BitVec.ofNat 64 o := by
  rw [eval_ptr (reg0 hX), Nat.add_comm o 8, BitVec.ofNat_add, ← BitVec.add_assoc]
  show R - 8#64 + 8#64 + BitVec.ofNat 64 o = _
  rw [BitVec.sub_add_cancel]

/-- RSP `R`: region `0`'s `8`. -/
theorem rsp_eval [Kraken.Labels] {X : Cut2} (hX : X.rs.head? = some frameR) :
    (Sym.ptr 0 8).eval (X.env (gI R la elA) d ret) = R :=
  (eval_ptr (reg0 hX) 8).trans (BitVec.sub_add_cancel _ _)

/-- **A load from the frame** is the word at `R + o`. -/
theorem frame_load [Kraken.Labels] {X : Cut2} (hX : X.rs.head? = some frameR) {o n v : Nat}
    (h : WordAt d.dmem (R + BitVec.ofNat 64 o) n v) :
    (X.env (gI R la elA) d ret).load 0 (o + 8) n = BitVec.ofNat 64 v :=
  LoopEnv.load_of_wordAt (base0 hX) (FrameAddress.frameW h)

/-- **A cut over the frame alone**, RSP `R`: the state matches. -/
theorem match_frame [Kraken.Labels] {X : Cut2} (hrs : X.rs = [frameR]) (hregs : X.regs = [(.rsp, .ptr 0 8)])
    (hw : X.words = []) (hl : X.labels = []) (ha : X.aliases = []) (hv : X.vregs = [])
    (hb : X.bounds = []) (hrsp : rspOf d = R) : Match (X.env (gI R la elA) d ret) X.S d := by
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w h ↦ by rw [hw] at h; cases h)
    (fun p h ↦ by rw [hl] at h; cases h) (fun p h ↦ by rw [ha] at h; cases h)
    (fun p h ↦ by rw [hv] at h; cases h) (fun p h ↦ by rw [hb] at h; cases h)
  rw [hregs, List.mem_singleton] at hp
  subst hp
  exact hrsp.trans (rsp_eval (by rw [hrs]; rfl)).symm

/-- The frame's region is data memory and does not wrap. -/
structure FrameMem (R : BitVec 64) (d : DataMem) : Prop where
  mapped : Mapped d (R - 8#64) 2808
  noWrap : NoWrap (R - 8#64) 2808

/-- **A cut over the frame alone** is well formed. -/
theorem wf_frame {X : Cut2} (hrs : X.rs = [frameR]) (hF : FrameMem R d.dmem) :
    (X.env (gI R la elA) d ret).WFRo := by
  refine Env.wf_of_ro (by rw [env_regions, hrs]; exact ⟨⟨hF.mapped, hF.noWrap⟩, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [env_regions, hrs] at h1 h2
  have := (List.getElem?_eq_some_iff.mp h1).1
  have := (List.getElem?_eq_some_iff.mp h2).1
  simp only [List.map_cons, List.map_nil, List.length_singleton] at *
  omega

/-- `keccak_steps`' word at `1328(%rsp)` as `cRes`' and `cPush`' known word. -/
theorem la_known [Kraken.Labels] {X : Cut2} (hX : X.rs.head? = some frameR)
    (h1 : (X.env (gI R la elA) d ret).regions[1]? = some (la, 24))
    (hla : WordAt d.dmem (R + 1328#64) 8 la.toNat) {i : Nat} (hi : i < 8) :
    d.dmem.get? ((X.env (gI R la elA) d ret).base 0 + BitVec.ofNat 64 (1336 + i)) =
      some (Sym.byteOf ((Sym.ptr 1 0).eval (X.env (gI R la elA) d ret)) i) := by
  rw [base0 hX]
  have e : (Sym.ptr 1 0).eval (X.env (gI R la elA) d ret) = la := by
    show (X.env (gI R la elA) d ret).base 1 + BitVec.ofInt 64 0 = la
    rw [Env.base_eq h1]; exact BitVec.add_zero la
  rw [e]
  exact LoopEnv.known_of_wordAt (o := 1336) (FrameAddress.frameW (o := 1328) hla) rfl hi

/-- **`cRes`**: RSP `R`, `keccak_steps`' address at `1328(%rsp)`. -/
theorem match_res [Kraken.Labels] (hrsp : rspOf d = R) (hla : WordAt d.dmem (R + 1328#64) 8 la.toNat) :
    Match (cRes.env (gI R la elA) d ret) cRes.S d := by
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p h ↦ by cases h)
    (fun p h ↦ by cases h) (fun p h ↦ by cases h) (fun p h ↦ by cases h)
  · simp only [cRes, List.mem_singleton] at hp
    subst hp
    exact hrsp.trans (rsp_eval (X := cRes) rfl).symm
  · simp only [cRes, List.mem_singleton] at hw
    subst hw
    exact la_known (X := cRes) rfl rfl hla hi

/-- **`cRes`** is well formed: the frame and `keccak_steps`' 24 bytes (read-only) apart. -/
theorem wf_res (hF : FrameMem R d.dmem) (hm : Mapped d.dmem la 24) (hnw : NoWrap la 24)
    (hap : Apart (R - 8#64) 2808 la 24) : (cRes.env (gI R la elA) d ret).WFRo := by
  refine Env.wf_of_ro ⟨⟨hF.mapped, hF.noWrap⟩, ⟨hm, hnw⟩, trivial⟩ ?_
  intro r r' b b' n n' hro hne h1 h2
  have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases r <;> interval_cases r'
  · exact absurd rfl hne
  · cases h1; cases h2; exact hap
  · exact absurd (List.mem_singleton_self 1) hro
  · exact absurd rfl hne

/-- **`cPush`**: RSP `R`, `keccak_steps`' address at `1328(%rsp)`, the new element at `elA`, the
address `laneElA` computes. -/
theorem match_push [Kraken.Labels] (hrsp : rspOf d = R) (hla : WordAt d.dmem (R + 1328#64) 8 la.toNat)
    (hel : laneElA.eval (cPush.env (gI R la elA) d ret) = elA) :
    Match (cPush.env (gI R la elA) d ret) cPush.S d := by
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p h ↦ by cases h)
    (fun p hp ↦ ?_) (fun p h ↦ by cases h) (fun p h ↦ by cases h)
  · simp only [cPush, List.mem_singleton] at hp
    subst hp
    exact hrsp.trans (rsp_eval (X := cPush) rfl).symm
  · simp only [cPush, List.mem_singleton] at hw
    subst hw
    exact la_known (X := cPush) rfl rfl hla hi
  · simp only [cPush, List.mem_singleton] at hp
    subst hp
    show laneElA.eval _ = (cPush.env (gI R la elA) d ret).base 2 + BitVec.ofInt 64 0
    rw [hel, Env.base_eq (b := elA) (n := 200) rfl]
    exact (BitVec.add_zero elA).symm

/-- **`cPush`** is well formed: the frame, `keccak_steps`' header and the new element pairwise
apart. -/
theorem wf_push (hF : FrameMem R d.dmem) (hm : Mapped d.dmem la 24) (hnw : NoWrap la 24)
    (hmE : Mapped d.dmem elA 200) (hnwE : NoWrap elA 200)
    (hFL : Apart (R - 8#64) 2808 la 24) (hFE : Apart (R - 8#64) 2808 elA 200)
    (hLE : Apart la 24 elA 200) : (cPush.env (gI R la elA) d ret).WFRo := by
  refine Env.wf_of_ro ⟨⟨hF.mapped, hF.noWrap⟩, ⟨hm, hnw⟩, ⟨hmE, hnwE⟩, trivial⟩ ?_
  intro r r' b b' n n' _ hne h1 h2
  have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have sym : ∀ {a a' : BitVec 64} {x x' : Nat}, Apart a x a' x' → Apart a' x' a x :=
    fun h ↦ Or.symm h
  interval_cases r <;> interval_cases r' <;> cases h1 <;> cases h2
  all_goals first
    | exact absurd rfl hne | exact hFL | exact sym hFL | exact hFE | exact sym hFE
    | exact hLE | exact sym hLE

/-- **A leaf's frame writes**: memory changed only in region `0`'s ranges `lim` is changed only in
`FrOff c L`, `L` their bounds. -/
theorem frame_writes [Kraken.Labels] {X : Cut2} (hX : X.rs.head? = some frameR) {c : OpCtx} (hR : R = c.R)
    (h8 : 8 ≤ c.R.toNat) {lim : List (Nat × Nat × Nat)} (h0 : ∀ q ∈ lim, q.1 = 0) {a : BitVec 64}
    (ha : ∃ p ∈ lim, ∃ b sz, (X.env (gI R la elA) d ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    FrOff c (lim.map (·.2)) a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := ha
  rw [h0 p hp, reg0 hX] at hb
  cases hb
  have e : (R - 8#64).toNat = c.R.toNat - 8 := by rw [hR]; exact toNat_sub_of_le (S := 8) h8
  rw [e] at h1 h2
  exact .inr ⟨p.2, List.mem_map.2 ⟨p, hp, rfl⟩, h1, h2⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
