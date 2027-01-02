module

public import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
public import ProverAsm.Contract.Prove.BuildEntry
public import ProverAsm.Witness.LayoutBuild
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Layout.X64.Build.S4.Args
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy
public meta import ProverAsm.Witness.ImageProveFits
public meta import ProverAsm.Witness.LayoutBuild

/-!
# One state at the build's start with a pool of two threads (x86-64)

**`build_start_two`**: at one state at directive 118 of `prove_execution`, `BuildPreHeld` and the pool's placement hold together with two threads and a pool that is set up, on each host with the facts of `HostFacts` and `ThreadFacts`. **`build_pre_two`** is the same for `BuildPre`, the form that the targets have.

- The pool, the runtime and `TABLES` are those of a later call of the prover (`FillTwo.lean`, `Witness/LaterCall.lean`). Worker `1` has not started.
- The frame and the arguments are those of `BuildPool.lean`, but the layout: it has one placed column, `q_keccak`, of `2 ^ 15` words at the start of a stack of `2 ^ 15` words. So the writer of the committed `KECCAK` witness has its window.

**What it does not show**: that a run of the prover comes to this state. The trace is empty.
-/

namespace ProverAsm.Witness.WriterStart

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp ex pg ins bk pl fr1Ws pgWs bkWs argsB sB trace0 length_ws usz_ws wordOf_ws vecEmpty rowsEmpty holds_z wordAt_z rowsBlocks_nil toNat_off inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL dL bufs own_sub)
open ProverAsm.Witness.ColdFill
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The state -/

/-- The placements: `q_keccak` alone, `2 ^ 15` words from the stack's start. -/
def pls : List (Option LeanVM.Protocol.Verifier.Placement) := List.replicate 5 none ++ [some ⟨15, 0⟩] ++ List.replicate 204 none

/-- The placements' words. -/
def plWs : List Nat := List.replicate 15 0 ++ [1, 15, 0] ++ List.replicate (3 * 204) 0

/-- The layout: no block, `pls`, `mu` `17` and `n_lanes` `16`, the heights `0` but `KECCAK`'s, `9`. -/
def layoutW : ProverAsm.Model.Layout.LayoutRs := ⟨[], [], [], pls, ⟨17, 16⟩, #v[0, 0, 0, 0, 0, 9], Vector.replicate 6 0⟩

/-- Its words. -/
def layWs : List Nat := [0, 8, 0, 0, 8, 0, 0, 8, 0, 210, pl.toNat, 210, 17, 16] ++ [0, 0, 0, 0, 0, 9] ++ List.replicate 6 0

/-- The execution's words: those of `LayoutBuild.lean`, with no bytecode count. -/
def execK : List Nat := [0, 8, 0, 1, 0, 4, 0] ++ (List.replicate 6 [0, 8, 0, 0]).flatten ++ [0, 8, 0, 1, 0, 0]

/-- The frame and the arguments. -/
def entsK : List Ent := [(rsp, 2432, fr1Ws.flatMap w), (rsp + 2432#64, 208, layWs.flatMap w), (rsp + 2640#64, 248, z 248),
  (pg, 24, pgWs.flatMap w), (ins, 48, z 48), (ex, 296, execK.flatMap w), (bk, 24, bkWs.flatMap w), (pl, 5040, plWs.flatMap w)]

/-- The regions that the arguments are read from. -/
def inRegsK : List (BitVec 64 × Nat) := [(pg, 24), (ins, 48), (ex, 296), (bk, 24), (rsp + 2432#64, 208), (pl, 5040)]

/-- The arguments. -/
def argsK : BuildArgs := { argsB with bytecodeCount := #[], layout := layoutW, inputs := fun p ↦ InRegions inRegsK p }

section
variable [Host] [End] (G C : Label → Nat)

/-- The memory. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] noncomputable def dK : DataMem := storeAll (dT G C) entsK

/-- The state at 118. -/
noncomputable def mK : MachineData := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := sB.regs, dmem := dK G C }

/-- A state at the entry of the function whose frame this is. -/
noncomputable def mE : MachineData := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := { rsp := 0x100B48, rsi := 0x300000 }, dmem := dK G C }

end

end

public section

theorem entsK_len : ∀ e ∈ entsK, e.2.2.length = e.2.1 := by heavy_decide

theorem layOkK : LayOk (entsK.map fun e ↦ (e.1, e.2.1)) := by heavy_decide

/-- Placement `i`'s words: its tag, and a `Some`'s `variable_count` and `index`. -/
theorem plWs_ok : ∀ i < 210, ∀ j < 3, (j = 0 → plWs[3 * i + j]! = (pls[i]!).elim 0 (fun _ ↦ 1)) ∧
    (j = 1 → ∀ p, pls[i]! = some p → plWs[3 * i + j]! = p.variableCount) ∧
    (j = 2 → ∀ p, pls[i]! = some p → plWs[3 * i + j]! = p.index) ∧ plWs[3 * i + j]! ≤ 15 := by
  heavy_decide

/-- The layout holds at each address `a0` with its 26 words, where its placements' buffer holds their words. -/
theorem layoutAt_of {d : DataMem} {a0 : BitVec 64} (hly : HoldsAt d a0 (layWs.flatMap w))
    (hpl : HoldsAt d pl (plWs.flatMap w)) :
    LayoutAt d a0 argsK.layout := by
  unfold ProverAsm.Contract.Bus.Callees.LayoutAt LBlocksVecAt Words6At
  refine ⟨⟨8, vecEmpty hly 0 (by decide) (by bv_omega) (by decide) (by decide) (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨8, vecEmpty hly 3 (by decide) rfl (by decide) (by decide) (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨8, vecEmpty hly 6 (by decide) rfl (by decide) (by decide) (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨pl, ⟨210, usz_ws hly 9 _ (by decide) rfl (by decide) (by decide),
        usz_ws hly 10 _ (by decide) (by simp only [off]; bv_omega) (by decide) (by decide),
        usz_ws hly 11 _ (by decide) (by simp only [off]; bv_omega)
          (by decide) (by decide),
        by decide, by decide, by decide, by decide⟩,
      fun i hi ↦ ?_⟩,
    usz_ws hly 12 _ (by decide) rfl (by decide) (by decide),
    usz_ws hly 13 _ (by decide) rfl (by decide) (by decide), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : i < 210 := hi
    have hb : ∀ j, off (off pl (24 * i)) (8 * j) = pl + BitVec.ofNat 64 (8 * (3 * i + j)) := fun j ↦ by
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 8 * j = 8 * (3 * i + j) by omega]
    have hw := plWs_ok i hi'
    have hl : 3 * i + 2 < plWs.length := (by omega : 3 * i + 2 < 630).trans_eq (by decide +kernel : 630 = plWs.length)
    have u : ∀ j < 3, UsizeAt d (off (off pl (24 * i)) (8 * j)) plWs[3 * i + j]! := fun j hj ↦
      usz_ws hpl (3 * i + j) _ (by omega) (hb j) (getElem!_pos plWs _ (by omega)).symm
        (by have := (plWs_ok i hi' j hj).2.2.2; omega)
    show OptPlacementAt d (off pl (24 * i)) (pls[i]'hi)
    rw [← getElem!_pos pls i hi]
    cases hp : pls[i]! with
    | none =>
      have := u 0 (by decide); rw [(hw 0 (by decide)).1 rfl, hp] at this
      simpa [OptPlacementAt] using this
    | some p =>
      simp only [OptPlacementAt]
      refine ⟨?_, ?_, ?_⟩
      · have := u 0 (by decide); rw [(hw 0 (by decide)).1 rfl, hp] at this; simpa using this
      · have := u 1 (by decide); rw [(hw 1 (by decide)).2.1 rfl p hp] at this; simpa using this
      · have := u 2 (by decide); rw [(hw 2 (by decide)).2.2.1 rfl p hp] at this; simpa using this
  · rw [show argsK.layout.taus[i] = [0, 0, 0, 0, 0, 9].getD i 0 by interval_cases i <;> rfl]
    refine usz_ws hly (14 + i) ([0, 0, 0, 0, 0, 9].getD i 0) (by simp [layWs]; omega) ?_ (by interval_cases i <;> rfl)
      (by interval_cases i <;> decide)
    show off (off a0 112) (8 * i) = _
    simp only [off]
    bv_omega
  · rw [show argsK.layout.rows[i] = 0 by interval_cases i <;> rfl]
    refine usz_ws hly (20 + i) 0 (by simp [layWs]; omega) ?_ (by interval_cases i <;> rfl) (by decide)
    show off (off a0 160) (8 * i) = _
    simp only [off]
    bv_omega

/-- No column of a table is placed. -/
theorem pls_some {c : Nat} {p : LeanVM.Protocol.Verifier.Placement} (h : pls.getD c none = some p) : c = 5 ∧ p = ⟨15, 0⟩ := by
  have hc : c < 210 := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by have : pls.length = 210 := by decide +kernel
                                     omega)] at h
    cases h
  have key : ∀ c < 210, pls.getD c none = if c = 5 then some ⟨15, 0⟩ else none := by decide +kernel
  rw [key c hc] at h
  split at h
  · rename_i e
    exact ⟨e, (Option.some.inj h).symm⟩
  · cases h

theorem shiftsFitK : ShiftsFit argsK.layout :=
  ⟨by decide, by decide, by decide, fun _ _ h => by rw [(pls_some h).2]; decide⟩

theorem tableVarsK : TableVars argsK.layout := fun t ht i _ _ h => by
  have hb : 6 ≤ LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have := (pls_some h).1
  omega

theorem placedOrderK : ProverAsm.Model.Witness.Columns.placedOrder pls = [(5, ⟨15, 0⟩)] := by
  have h : (pls.zipIdx.filterMap fun (p?, i) ↦ p?.map (i, ·)) = [(5, ⟨15, 0⟩)] := by decide +kernel
  unfold ProverAsm.Model.Witness.Columns.placedOrder
  rw [h]
  simp

/-- The windows of the carve: column `5` has the whole stack. -/
@[expose] def winsK : Array ProverAsm.Model.Witness.Columns.Win := (Array.replicate 210 ProverAsm.Model.Witness.Columns.Win.empty).set! 5 ⟨.stack, 0, 32768⟩

theorem carveK : ProverAsm.Model.Witness.Columns.carve 32768 (ProverAsm.Model.Witness.Columns.placedOrder pls) (Array.replicate 210 ProverAsm.Model.Witness.Columns.Win.empty) 0 =
    some (winsK, 32768) := by
  rw [placedOrderK]
  rfl

theorem carveOkK : CarveOk argsK.layout := ⟨32768, (winsK, 32768), rfl, carveK⟩

theorem rowsFitK : RowsFitTaus argsK := fun t _ => by
  show fillRows _ trace0 ≤ _
  generalize ProverAsm.Model.Witness.Tables.tables.getD t .set = k
  cases k <;> simp [fillRows, trace0]

section
variable [Host] [End] {G C : Label → Nat} {B S : Nat} {q : BitVec 64}

theorem holdK {e : Ent} (he : e ∈ entsK) : HoldsAt (dK G C) e.1 e.2.2 := by
  unfold dK
  exact holdsAt_storeAll entsK _ entsK_len layOkK e he

theorem k_fr1 : HoldsAt (dK G C) rsp (fr1Ws.flatMap w) := holdK (e := (rsp, 2432, fr1Ws.flatMap w)) (List.mem_of_getElem? (i := 0) rfl)
theorem k_lay : HoldsAt (dK G C) (rsp + 2432#64) (layWs.flatMap w) := holdK (e := ((rsp + 2432#64), 208, layWs.flatMap w)) (List.mem_of_getElem? (i := 1) rfl)
theorem k_pg : HoldsAt (dK G C) pg (pgWs.flatMap w) := holdK (e := (pg, 24, pgWs.flatMap w)) (List.mem_of_getElem? (i := 3) rfl)
theorem k_ins : HoldsAt (dK G C) ins (z 48) := holdK (e := (ins, 48, z 48)) (List.mem_of_getElem? (i := 4) rfl)
theorem k_ex : HoldsAt (dK G C) ex (execK.flatMap w) := holdK (e := (ex, 296, execK.flatMap w)) (List.mem_of_getElem? (i := 5) rfl)
theorem k_bk : HoldsAt (dK G C) bk (bkWs.flatMap w) := holdK (e := (bk, 24, bkWs.flatMap w)) (List.mem_of_getElem? (i := 6) rfl)
theorem k_pl : HoldsAt (dK G C) pl (plWs.flatMap w) := holdK (e := (pl, 5040, plWs.flatMap w)) (List.mem_of_getElem? (i := 7) rfl)

omit [Host] [End] in
theorem entsK_at : ∀ e ∈ entsK, 0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x220018 := by heavy_decide

/-- Off the arguments the memory is the one of the fill. -/
theorem sameK (h : q.toNat < 0x100000 ∨ 0x220018 ≤ q.toNat) : (dK G C).get? q = (dT G C).get? q := by
  unfold dK
  refine get?_storeAll_out q entsK _ fun e he i hi e' ↦ ?_
  rw [entsK_len e he] at hi
  have h1 := entsK_at e he
  have h2 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := toNat_off rfl i (by omega)
  rw [e'] at h2
  omega

theorem someK (h : q.toNat < 0x40001000) : ((dK G C).get? q).isSome := by
  by_cases h1 : ∃ e ∈ entsK, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdK he i (by rw [entsK_len e he]; exact hi)]
    rfl
  · unfold dK
    rw [get?_storeAll_out q entsK _ fun e he i hi e' ↦ h1 ⟨e, he, e' ▸ ProverAsm.Runtime.inRange_add (by rwa [entsK_len e he] at hi)⟩]
    exact dT_some h

theorem keptK : Kept (dT G C) (dK G C) := fun q hq ↦ by
  by_cases h : q.toNat < 0x40001000
  · exact someK h
  · rwa [sameK (.inr (by omega))]

/-! ## Where the bytes are -/

omit [End] in
/-- A region of the image is among the GOT slots or in the windows, by address. -/
theorem image_where (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed ++ proveImageAll.writable) (hq : InRange r.1 r.2 q) :
    q.toNat < 4744 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) := by
  obtain ⟨A, e, h⟩ := region_at hF hr
  have key : ∀ l, ImageWindows.Inside (ImageWindows.idxAddr proveLabels) (fun _ ↦ 0x4000) l r → 0x1000000 ≤ q.toNat := fun l ⟨D, e', h1, h2⟩ ↦ by
    have hD : D % 2 ^ 64 = A % 2 ^ 64 := by
      have := congrArg BitVec.toNat (e'.symm.trans e)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have h1 : 0x1000000 + 0x4000 * proveLabels.idxOf l ≤ D := h1
    have h2 : D + r.2 ≤ 0x1000000 + 0x4000 * proveLabels.idxOf l + 0x4000 := h2
    have hn := hF.few
    have hx : proveLabels.idxOf l ≤ proveLabels.length := List.idxOf_le_length
    rw [e'] at hq
    have := rgN hq (by omega)
    omega
  have hq' := hq
  rw [e] at hq'
  have := rgN hq' (by omega)
  rcases List.mem_append.mp hr with hr | hr
  · rcases ImageWindows.fixed_inside (windows hF) prove_fits hr with ⟨l, -, h'⟩ | ⟨l, hl, rfl⟩
    · exact .inr ⟨key l h', this.2.trans_le h⟩
    · obtain ⟨e2, h1, h2⟩ := hF.slot l (List.mem_append_left _ hl)
      rw [show ((gotAddr l, 8) : BitVec 64 × Nat).1 = _ from e2] at hq
      have := rgN hq (by dsimp only; omega)
      dsimp only at this
      exact .inl (by omega)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact .inr ⟨key s.1 (ImageWindows.static_inside (windows hF) prove_fits hs), this.2.trans_le h⟩

theorem same_image (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : (dK G C).get? q = (dT G C).get? q :=
  sameK (by have := image_where hF (List.mem_append_left _ hr) hq; omega)

theorem rspK : rspOf (mK G C) = 0x100000#64 := rfl

theorem rspE : rspOf (mE G C) = 0x100B48#64 := rfl

omit [Host] [End] in
theorem low_of {a : Nat} (h : S ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a - BitVec.ofNat 64 S = BitVec.ofNat 64 (a - S) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem lowK (hS : S ≤ 0x40000) : rspOf (mK G C) - BitVec.ofNat 64 S = BitVec.ofNat 64 (0x100000 - S) := low_of (a := 0x100000) (by omega) (by decide)

theorem lowE (hS : S ≤ 0x40000) : rspOf (mE G C) - BitVec.ofNat 64 (S + 2888) = BitVec.ofNat 64 (0x100000 - S) :=
  (low_of (a := 0x100B48) (S := S + 2888) (by omega) (by decide)).trans (congrArg _ (by omega))

theorem scrE (hS : S ≤ 0x40000) (h : scratchRet (mE G C) (S + 2888) q) : 0xC0000 ≤ q.toNat ∧ q.toNat < 0x100B50 := by
  unfold scratchRet at h
  rw [lowE hS] at h
  have := rgN h (by omega)
  omega

theorem fragK (h : Fragment.InFrag (mK G C) 2888 q) : 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 := by
  have e : Fragment.fragBase (mK G C) = BitVec.ofNat 64 0xFFFF8 := BitVec.eq_of_toNat_eq ((Fragment.fragBase_toNat (by rw [rspK]; decide)).trans (by rw [rspK]; decide))
  unfold Fragment.InFrag at h
  rw [e] at h
  have := rgN h (by decide)
  omega

theorem stackK (h8 : 8 ≤ S) (hS : S ≤ 0x40000) (h : scratch (mK G C) S q ∨ Fragment.InFrag (mK G C) 2888 q) : scratchRet (mE G C) (S + 2888) q := by
  have hb : 0x100000 - S ≤ q.toNat ∧ q.toNat < 0x100B48 := by
    rcases h with h | h
    · have h : InRange (rspOf (mK G C) - BitVec.ofNat 64 S) S q := h
      rw [lowK hS] at h
      have := rgN h (by omega)
      omega
    · have := fragK h
      omega
  unfold scratchRet
  rw [lowE hS]
  exact rgN' (A := 0x100000 - S) (n := S + 2888 + 8) ⟨by omega, by omega⟩ (by omega)

/-! ## The runtime, the pool and the image -/

omit [Host] [End] in
theorem ownK (h : σL.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := (own2 (own_sub h)).1

omit [Host] [End] in
theorem live_at {b : BitVec 64 × Nat} (hb : b ∈ σL.live) (h : InRange b.1 b.2 q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  have := LaterCall.live_atL hb h
  omega

theorem rtK (hF : HostFacts G C) : RtAt (wrt B) σL (dK G C) := by
  obtain ⟨h1, h2, h3⟩ := rtT (B := B) hF
  refine RtAt.of_keep ⟨h1, h2, h3⟩ keptK (fun p hp ↦ sameK (.inr (by have := ownK hp; omega))) fun l hl i hi ↦ sameK (.inl ?_)
  obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
  rw [e, nat_add (by omega)]
  omega

theorem rtPreK (hF : HostFacts G C) (hS : S ≤ 0x40000) : RtPre (wrt B) S σL (mK G C) := by
  obtain ⟨h1, h2, h3⟩ := rtK (B := B) hF
  have key : ∀ {q}, scratchRet (mK G C) S q → 0xC0000 ≤ q.toNat ∧ q.toNat < 0x100008 := fun h ↦ by
    unfold scratchRet at h
    rw [lowK hS] at h
    have := rgN h (by omega)
    omega
  refine ⟨⟨show S ≤ 0x100000 by omega, show 0x100000 + 8 ≤ 2 ^ 64 by decide, fun i hi ↦ ?_⟩, h1, h2, fun q hq ho ↦ ?_, h3, fun l hl i hi hs ↦ ?_⟩
  · have := key (ProverAsm.Runtime.inRange_add hi)
    exact someK (by omega)
  · have := key hq
    have := ownK ho
    omega
  · have := key hs
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

theorem static_same (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (hq : InRange (addrOf s.1) s.2 q) : (dK G C).get? q = (dT G C).get? q :=
  sameK (.inr (by have := static_low hF hs hq; omega))

/-- The pool's memory and the threads' is off the arguments. -/
theorem work_high (hF : HostFacts G C) (hT : ThreadFacts C) (h : DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) : 0x220018 ≤ q.toNat := by
  rcases work_at hF h with h | ⟨i, hi, h⟩ | ⟨s, hs, -, h⟩
  · omega
  · have := word_at hT hi h
    omega
  · have := static_low hF hs h
    omega

theorem arr_same : ∀ q, InRange wE (workerBytes * 2) q → (dK G C).get? q = (dT G C).get? q := fun q hq ↦ by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
  exact sameK (.inr (by omega))

theorem reads_back (hF : HostFacts G C) (h : DispatchReads pE wE 2 cellW (dK G C) q ∨ WorkerMem σL wE 2 tbE (dK G C) q) :
    DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q := by
  have key := fun h ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ ↦ arr_same (G := G) (C := C)) q).mp h
  rcases h with (h | h) | ⟨i, hi, ⟨-, -, hw, -⟩ | h⟩ | ⟨h2, h⟩
  · exact .inl (.inl (key h))
  · exact .inl (.inr h)
  · have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
    refine absurd (hw.of_agree fun j hj ↦ ?_) (WarmProve.not_started (G := G) (C := C) hi)
    have := ha i hi j hj
    rw [sameK (.inr (by omega)), dT_heap (by omega)]
    exact (LaterCall.dL_high hF (by omega) (by omega)).symm
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · exact .inr (.inr ⟨h2, h⟩)

theorem readyK (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σL 2 pE wE cellW (scW C) (dK G C) := by
  refine PoolReady.of_agree (poolT hF hT) ⟨rfl, rfl⟩ (rtK (B := 0) hF).2.1 (fun q _ hm ↦ keptK q hm) (fun q hq _ ↦ sameK (.inr ?_)) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ .inl h)
    fun q ⟨i, _, hi, hx⟩ ↦ sameK (.inr (by have := word_at hT hi (.inl hx); omega))
  rcases hq with hq | ⟨i, hi, h⟩
  · exact work_high hF hT (.inl hq)
  · have := regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
    omega

theorem gptK (hF : HostFacts G C) {i : Nat} (hi : i < 56) : (dK G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dT G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) :=
  static_same hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)

theorem blocksK (hF : HostFacts G C) : gPowBlocks (dK G C) = bufs := (gPowBlocks_same fun _ hi ↦ gptK hF hi).trans (blocksT hF)

theorem tablesK (hF : HostFacts G C) : GPowTablesAt σL (dK G C) ∧ TablesBuilt (dK G C) := by
  refine ⟨gPowTables_same (tablesT hF).1 (fun _ hi ↦ gptK hF hi) fun q hq ↦ sameK (.inr ?_), (wordOf_congr fun i hi ↦ ?_).trans (tablesT hF).2⟩
  · rw [blocksT hF] at hq
    have := LaterCall.bufs_at hq
    omega
  · rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact gptK hF (by omega)

theorem holeK : HoleUnmapped (dK G C) := fun p hp ↦ by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  rw [sameK (.inr (by omega)), dT_get, ite_eq_right (by omega)]
  rfl

theorem placementK (hF : HostFacts G C) (hT : ThreadFacts C) : Wave0.Runtime.PoolPlacement σL 2 pE wE cellW (scW C) (dK G C) := by
  have h := placementT hF hT
  refine ⟨fun q hq ↦ h.scratch q (reads_back hF hq), h.starts, h.tables, fun q hq ↦ ?_⟩
  have := h.buffers q ((blocksT hF).symm ▸ blocksK hF ▸ hq)
  exact ⟨fun hx ↦ this.1 (reads_back hF hx), this.2⟩

omit [End] in
theorem task_at (hF : HostFacts G C) (h : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q) : 0x30000000 ≤ q.toNat := by
  have := localC hF proveImageAll_statics.inTask h
  dsimp only at this
  omega

omit [End] in
theorem task_self : InRange (tbP + addrOf inTaskDtpoffLabel) 1 (tbP + addrOf inTaskDtpoffLabel) := ProverAsm.Runtime.inRange_self (by decide)

theorem inTaskK (hF : HostFacts G C) (hT : ThreadFacts C) : WordAt (dK G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 :=
  (entryT (B := 0) (S := 0) hF hT (by decide)).inTask.of_agree fun i hi ↦ sameK (.inr (show 0x220018 ≤ (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i).toNat by have := task_at hF (ProverAsm.Runtime.inRange_add hi); omega))

/-- A byte below the heap or of the thread's block is none of the runtime's, in no block and in no object of the call. -/
theorem off_runK (hS : S ≤ 0x40000) (h : q.toNat < 4744 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ 0x30000000 ≤ q.toNat) :
    OffRun σL (S + 2888) 0 (fun _ ↦ False) 0 0 (mE G C) q := by
  refine ⟨fun ho ↦ by have := ownK ho; omega, fun b hb hx ↦ by have := live_at hb hx; omega, ?_⟩
  rintro (hx | hx | hx | hx)
  · exact hx
  · have hx : InRange (BitVec.ofNat 64 0x300000) 32 q := hx
    have := rgN hx (by decide)
    omega
  · exact absurd hx (Nat.not_lt_zero _)
  · have := scrE hS hx
    omega

theorem callK (hF : HostFacts G C) (hS : S ≤ 0x40000) : CallImage proveImageAll σL tbP (C scratchDtpoffLabel) (S + 2888) 0 (fun _ ↦ False) 0 0 (mE G C) where
  link := link_ok hF
  file := (fileT hF).of_same fun _ hr _ hq ↦ same_image hF hr hq
  loader := (loaded hF).loader.of_same fun _ hr _ hq ↦ (same_image hF hr hq).trans ((dT_fixed hF hr hq).trans (dC_fixed hF hr hq))
  held := {
    held := fun r hr ↦ ⟨fun i hi ↦ someK (by have := image_where hF hr (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦ off_runK hS (by have := image_where hF hr hq; omega)⟩
    cells := fun r hr ↦ by
      obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
      have key : ∀ q, InRange r.1 r.2 q → 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := fun q hq ↦ by
        rw [e] at hq
        have := rgN hq (by omega)
        omega
      exact ⟨fun i hi ↦ someK (by have := key _ (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦ off_runK hS (.inr (.inr (key q hq).1))⟩
    cellsNoWrap := (EntryProve.held_apart hF).cellsNoWrap
    cellsGot := (EntryProve.held_apart hF).cellsGot
    cellsOff := (EntryProve.held_apart hF).cellsOff
    cellsApart := (EntryProve.held_apart hF).cellsApart }

/-! ## What the call holds -/

/-- The bytes that the call holds. -/
noncomputable abbrev holdOfK (G C : Label → Nat) : HoldSet := warmHold σL tbP 2 pE wE (scW C) (mE G C).dmem

omit [End] in
theorem fixed_where (hF : HostFacts G C) (h : InRegions proveImageAll.fixed q) : (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧ GotApart q 1 := by
  obtain ⟨r, hr, hq⟩ := h
  exact ⟨image_where hF (List.mem_append_left _ hr) hq, got_one ((link_ok hF).got r (List.mem_append_left _ hr)) hq⟩

omit [End] in
theorem tls_where (hT : ThreadFacts C) {i : Nat} (h : TlsByte (scW C) i q) (hi : i < 2) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  rcases h with h | h
  · exact regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
  · exact word_at hT hi h

/-- **A held byte** is a GOT slot's or from the image on, and none of the runtime's slots. -/
theorem held_where (hF : HostFacts G C) (hT : ThreadFacts C) (h : (holdOfK G C).F q) : (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat) ∧ GotApart q 1 := by
  have hi : 0x1000000 ≤ q.toNat → (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat) ∧ GotApart q 1 := fun h ↦ ⟨.inr h, WarmProve.got_byte hF (by omega)⟩
  rcases h with h | (h | ⟨r, hr, h⟩ | h | ⟨i, hi', h⟩) | ⟨b, hb, -, h⟩
  · have h : 2 ^ 62 ≤ q.toNat := h.1
    exact hi (by omega)
  · have := fixed_where hF h
    exact ⟨this.1.imp_right (·.1), this.2⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact hi (static_low hF (warmStatics_prove l hl) h).1
  · have := localC hF proveImageAll_statics.inTask h
    exact hi (by omega)
  · exact hi (by have := tls_where hT h hi'; omega)
  · exact hi (by have := live_at hb h; omega)

theorem heldK (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x40000) : HeldAt (holdOfK G C) (S + 2888) σL (mE G C) where
  toHeld := warmHold_held (cold := none) (cell := cellW) (callK hF hS) (rtK (B := 0) hF).2.1 (readyK hF hT) (holeK)
  stack q hq hx := by
    have := (held_where hF hT hq).1
    have := scrE hS hx
    omega
  got l hl i hi hx := (held_where hF hT hx).2 l hl i hi (ProverAsm.Runtime.inRange_self (by decide))

theorem baseK (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x40000) :
    WarmBaseAt none σL (mE G C) tbP (C scratchDtpoffLabel) (S + 2888) 0 (fun _ ↦ False) 0 0 2 pE wE cellW (scW C) where
  image := callK hF hS
  poolReady := readyK hF hT
  tbs := rfl
  offEq := rfl
  inTask := inTaskK hF hT
  hole := holeK
  cells i hi q hq hx := by
    have := tls_where hT hq hi
    have := (fixed_where hF hx).1
    omega
  threads i _ hi hx := (task_off hF hT task_self).2 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hx⟩

theorem startK (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : WarmAtStart none (mE G C) S σL 2 pE wE cellW tbP (scW C) (mK G C) where
  ready := readyK hF hT
  tables := (tablesK hF).1
  inTask := inTaskK hF hT
  hole := holeK
  image := HeldTo.of_at (heldK hF hT hS) (heldK hF hT hS).toHeld rfl (fun q hq ↦ ⟨.inr (.inl (.inl hq)), fun hx ↦ by
      have hx : 2 ^ 62 ≤ q.toNat := hx.1
      have := (fixed_where hF hq).1
      omega⟩) (fun b hb q hq hx ↦ by
      have := live_at (mem_warm.1 hb).1 hx
      have := (fixed_where hF hq).1
      omega) (fun _ ↦ stackK h8 hS) (baseK hF hT hS).cells
  cellOff := by
    have h : InRange (tbP + addrOf inTaskDtpoffLabel) 1 (tbP + addrOf inTaskDtpoffLabel) := ProverAsm.Runtime.inRange_self (by decide)
    have := localC hF proveImageAll_statics.inTask h
    dsimp only at this
    refine ⟨⟨fun ho ↦ ?_, fun b hb hx ↦ ?_⟩, fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have := ownK ho
      omega
    · have := live_at hb hx
      omega
    · have := scrE hS (stackK h8 hS (.inl hx))
      omega
    · have := fragK hx
      omega
  cellScr i hi hx := (task_off hF hT task_self).2 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hx⟩

/-! ## The arguments -/

theorem exec_mK : proveBuildLoc.exec (mK G C) = ex := by
  show BitVec.ofNat 64 (wordOf (dK G C) (off rsp 192) 8) = ex
  rw [wordOf_ws (b := off rsp 192) k_fr1 24 ex.toNat (by decide +kernel) (by decide) (by decide +kernel) (by decide)]
  decide

/-- The arguments hold in a memory that holds their bytes. -/
theorem at_ofK (d : DataMem) (hpg : HoldsAt d pg (pgWs.flatMap w)) (hins : HoldsAt d ins (z 48)) (hex : HoldsAt d ex (execK.flatMap w)) (hbk : HoldsAt d bk (bkWs.flatMap w))
    (hly : HoldsAt d (rsp + 2432#64) (layWs.flatMap w)) (hpl : HoldsAt d pl (plWs.flatMap w)) : argsK.At proveBuildLoc (mK G C) d := by
  rw [BuildArgs.At, exec_mK, show proveBuildLoc.blocks (mK G C) = bk from rfl, show proveBuildLoc.program (mK G C) = pg from rfl, show proveBuildLoc.layout (mK G C) = rsp + 2432#64 from rfl]
  refine ⟨⟨⟨by unfold NoWrap; decide, usz_ws hex 3 _ (by decide) (by decide) (by decide) (by decide),
      vecEmpty hex 0 (by decide) (by decide) (by decide) (by decide) (by decide), by unfold NoWrap; decide,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    usz_ws hex 0 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 5 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 6 _ (by decide) (by decide) (by decide) (by decide),
    ⟨rowsEmpty _ _ hex 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      ⟨8, ⟨0, usz_ws hex 31 _ (by decide) (by decide) (by decide) (by decide), usz_ws hex 32 _ (by decide) (by decide) (by decide) (by decide),
        usz_ws hex 33 _ (by decide) (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      usz_ws hex 34 _ (by decide) (by decide) (by decide) (by decide)⟩,
    usz_ws hex 35 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 36 _ (by decide) (by decide) (by decide) (by decide)⟩, ?_, ?_,
    usz_ws hbk 0 _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  · refine ⟨ins, ⟨1, usz_ws hpg 0 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 1 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 2 _ (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by simpa [argsK, argsB] using hi
    exact ⟨mapped_of hins 48 (by decide), by unfold NoWrap; decide, holds_z hins 0 1 (by decide) (by decide),
      wordAt_z hins 4 4 (by decide) (by decide), wordAt_z hins 8 4 (by decide) (by decide), wordAt_z hins 12 4 (by decide) (by decide)⟩
  · exact ⟨vecEmpty hbk 0 (by decide) (by decide) (by decide) (by decide) (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact layoutAt_of hly hpl

theorem atK : argsK.At proveBuildLoc (mK G C) (dK G C) := at_ofK _ k_pg k_ins k_ex k_bk k_lay k_pl

/-- A region of the arguments holds in each memory that agrees with this one on them. -/
theorem agreeK {d : DataMem} (hd : ∀ p, argsK.inputs p → d.get? p = (dK G C).get? p) {a : BitVec 64} {bs : List UInt8} (h : HoldsAt (dK G C) a bs) (n : Nat) (hl : bs.length = n)
    (hr : (a, n) ∈ inRegsK) : HoldsAt d a bs := fun i hi ↦ (hd _ ⟨_, hr, ProverAsm.Runtime.inRange_add (hl ▸ hi)⟩).trans (h i hi)

/-- A byte of the arguments is the caller's. -/
theorem callerK (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x40000) (h : 0x200000 ≤ q.toNat ∧ q.toNat < 0x220018) : CallerByte (holdOfK G C) (S + 2888) (mE G C) σL (mK G C) q where
  some := someK (by omega)
  own ho := by
    have := ownK ho
    omega
  got := WarmProve.got_byte hF (by omega)
  stack hx := by
    have := scrE hS hx
    omega
  held hx := by
    have := (held_where hF hT hx).1
    omega

theorem readsK : buildReads proveBuildLoc (mK G C) = [(ex, 296), (bk, 24), (pg, 24), (ins, 48)] := by
  have h8 : wordOf (mK G C).dmem (off pg 8) 8 = ins.toNat := wordOf_ws (b := off pg 8) k_pg 1 _ (by decide) (by decide) (by decide) (by decide)
  have h16 : wordOf (mK G C).dmem (off pg 16) 8 = 1 := wordOf_ws (b := off pg 16) k_pg 2 1 (by decide) (by decide) (by decide) (by decide)
  rw [buildReads, exec_mK, show proveBuildLoc.blocks (mK G C) = bk from rfl, show proveBuildLoc.program (mK G C) = pg from rfl, h8, h16]
  rfl

theorem traceK : traceBlocks (mK G C).dmem (off (proveBuildLoc.exec (mK G C)) 56) = [] := by
  rw [exec_mK]
  show traceBlocks (dK G C) (off ex 56) = []
  have e := fun k (hk : k < execK.length) (b : BitVec 64) (hb : b = ex + BitVec.ofNat 64 (8 * k)) ↦
    wordOf_ws (n := execK[k]) (k_ex (G := G) (C := C)) k hk hb rfl ((by decide : ∀ x ∈ execK, x < 2 ^ 64) _ (List.getElem_mem hk))
  rw [traceBlocks,
    rowsBlocks_nil ((e 7 (by decide) (off ex 56) (by decide)).trans rfl) ((e 9 (by decide) (off (off ex 56) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 11 (by decide) (off (off ex 56) 32) (by decide)).trans rfl) ((e 13 (by decide) (off (off (off ex 56) 32) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 15 (by decide) (off (off ex 56) 64) (by decide)).trans rfl) ((e 17 (by decide) (off (off (off ex 56) 64) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 19 (by decide) (off (off ex 56) 96) (by decide)).trans rfl) ((e 21 (by decide) (off (off (off ex 56) 96) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 23 (by decide) (off (off ex 56) 128) (by decide)).trans rfl) ((e 25 (by decide) (off (off (off ex 56) 128) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 27 (by decide) (off (off ex 56) 160) (by decide)).trans rfl) ((e 29 (by decide) (off (off (off ex 56) 160) 16) (by decide)).trans rfl),
    ownedBlock, e 31 (by decide) (off (off ex 56) 192) (by decide)]
  simp only [List.append_nil, List.nil_append]
  exact ite_eq_left (by decide)

omit [Host] [End] in
theorem takenK : argsK.taken = [] := by simp [BuildArgs.taken, argsK, argsB]

theorem regionsK : argRegions argsK (mK G C) = [(ex, 296), (bk, 24), (pg, 24), (ins, 48)] := by
  rw [argRegions, readsK, takenK, traceK]
  rfl

theorem placeK : vecBlock (mK G C).dmem (off (proveBuildLoc.layout (mK G C)) 72) 24 = (pl, 5040) := by
  have hL : proveBuildLoc.layout (mK G C) = rsp + 2432#64 := rfl
  have e1 : wordOf (dK G C) (off (off (rsp + 2432#64) 72) 8) 8 = pl.toNat := wordOf_ws k_lay 10 pl.toNat (by decide) (by decide) (by decide) (by decide)
  have e2 : wordOf (dK G C) (off (rsp + 2432#64) 72) 8 = 210 := wordOf_ws k_lay 9 210 (by decide) (by decide) (by decide) (by decide)
  unfold vecBlock
  rw [hL, show (mK G C).dmem = dK G C from rfl, e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The layout's heap bytes are off the frame, and the fragment frees nothing. -/
theorem layoutOffK : LayoutOff proveBuildLoc argsK (mK G C) := by
  intro d a0 hd hw
  have hL : proveBuildLoc.layout (mK G C) = rsp + 2432#64 := rfl
  rw [hL] at hw
  have h208 : (layWs.flatMap w).length = 208 := by rw [length_ws]; decide
  have h5040 : (plWs.flatMap w).length = 5040 := by rw [length_ws]; decide +kernel
  refine layoutAt_of (fun i hi ↦ (hw i (Nat.lt_of_lt_of_eq hi h208)).trans (k_lay i hi)) fun i hi ↦ ?_
  have hv := k_pl (G := G) (C := C) i hi
  have hin : InRange pl 5040 (pl + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_eq hi h5040)
  have hb := inRange_bound (by decide : pl.toNat = 0x214000) hin (by decide)
  refine (hd _ ⟨(pl, 5040), by decide, hin⟩ ?_ (fun hx ↦ ?_) (by rw [takenK]; exact fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil)).trans hv
  · rw [show (mK G C).dmem = dK G C from rfl, hv]
    rfl
  · have := inRange_bound (by decide : (0x100000#64 : BitVec 64).toNat = 0x100000) (rspK (G := G) (C := C) ▸ hx) (by decide)
    have e : proveBuildLoc.frameBytes = 2888 := rfl
    omega

omit [Host] [End] in
theorem rowsK : BuildRows argsK where
  length := by show pls.length = _; rw [ProverAsm.Witness.LayoutBuild.nColumns_210]; rfl
  lanes c h1 h2 := by
    show pls.getD c none = none
    cases h : pls.getD c none with
    | none => rfl
    | some p => have := (pls_some h).1; omega
  vars := tableVarsK
  carve := carveOkK
  window p h := by
    have := (pls_some (c := 4) h).1
    omega
  counts i hi := by
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    decide
  counters i hi := absurd hi (Nat.not_lt_zero _)
  rows := rowsFitK
  keccak := by decide

theorem argsInK (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : BuildIn (wrt B) (holdOfK G C) (S + 2888) S (mE G C) σL (mK G C) argsK where
  df := rfl
  align := by rw [rspK]; decide
  rt := rtPreK hF hS
  low := by rw [rspK]; decide
  top := by rw [rspK]; unfold NoWrap; decide
  stack _ := stackK h8 hS
  frame q hq := by
    have := fragK hq
    exact ⟨someK (by omega), fun ho ↦ by have := ownK ho; omega, WarmProve.got_byte hF (by omega)⟩
  offLive b hb := by
    have h1 := ((LaterCall.heapL (G := G) (C := C) hF).1.live b hb).1
    have e : (Fragment.fragBase (mK G C)).toNat = 0xFFFF8 := (Fragment.fragBase_toNat (by rw [rspK]; decide)).trans (by rw [rspK]; decide)
    have e1 : heapStart = 0x10000010 := rfl
    unfold Apart
    rw [e]
    omega
  liveIn := by
    show wordOf (dK G C) (off rsp 112) 8 = wordOf (dK G C) (off pg 16) 8
    rw [wordOf_ws (b := off rsp 112) k_fr1 14 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide), wordOf_ws (b := off pg 16) k_pg 2 1 (by decide) (by decide) (by decide) (by decide)]
  atStart := atK.atStart (rtK (B := 0) hF).2.1 fun b hb ↦ by rw [takenK] at hb; exact absurd hb List.not_mem_nil
  at_ _ d hd := at_ofK d (agreeK hd k_pg 24 (by rw [length_ws]; rfl) (by decide)) (agreeK hd k_ins 48 (List.length_replicate ..) (by decide))
    (agreeK hd k_ex 296 (by rw [length_ws]; decide) (by decide)) (agreeK hd k_bk 24 (by rw [length_ws]; rfl) (by decide))
    (agreeK hd k_lay 208 (by rw [length_ws]; decide +kernel) (by decide)) (agreeK hd k_pl 5040 (by rw [length_ws]; decide +kernel) (by decide))
  inputs p hp := by
    obtain ⟨r, hr, hx⟩ := hp
    have hb : ∀ r ∈ inRegsK, r = (rsp + 2432#64, 208) ∨ (0x200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x220018) := by decide
    rcases hb r hr with rfl | h
    · exact .inr hx
    · exact .inl (callerK hF hT hS (by have := inRange_bound rfl hx (by omega); omega))
  mine r hr := by
    rw [regionsK] at hr
    have hb : ∀ r ∈ ([(ex, 296), (bk, 24), (pg, 24), (ins, 48)] : List (BitVec 64 × Nat)), 0 < r.2 ∧ 0x200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x220018 := by decide
    obtain ⟨h0, h1, h2⟩ := hb r hr
    exact ⟨h0, by unfold NoWrap; omega, fun q hq ↦ callerK hF hT hS (by have := inRange_bound rfl hq (by omega); omega)⟩
  apart := by
    rw [regionsK]
    unfold Apart
    decide
  live b hb := by
    rw [takenK, traceK] at hb
    exact absurd hb List.not_mem_nil
  rows := rowsK
  shifts := shiftsFitK
  placeWrap := by
    rw [placeK]
    exact noWrap_of (by decide)
  place p hp := by
    rw [placeK] at hp
    exact ⟨⟨_, by decide, hp⟩, callerK hF hT hS (by have := inRange_bound (by decide : pl.toNat = 0x214000) hp (by decide); omega)⟩
  layoutOff := layoutOffK

/-! ## The premises -/

/-- **The build's precondition and the pool's placement hold at one state, with a pool of two threads.** -/
theorem build_start_two (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    BuildPreHeld (wrt B) S σL 2 pE wE cellW tbP (scW C) proveBuildLoc argsK (mK G C) ∧ Wave0.Runtime.PoolPlacement σL 2 pE wE cellW (scW C) (mK G C).dmem := by
  have hP := placementK hF hT
  have F : StartFacts none (wrt B) σL σL σL (mE G C) (mE G C) (mK G C) tbP (C scratchDtpoffLabel) (S + 2888) 0 (fun _ ↦ False) 0 0 2 pE wE cellW (scW C) (S + 2888) S argsK :=
    ⟨baseK hF hT hS, ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩, (rtK (B := 0) hF).2.1, (tablesK hF).1, (tablesK hF).2, build_link hF, heldK hF hT hS, startK hF hT h8 hS, (heldK hF hT hS).toHeld, argsInK hF hT h8 hS, h8⟩
  exact ⟨⟨F.buildPre, by unfold BuildArgs.LanesHeld; decide⟩, hP⟩

/-! ## The statement's precondition -/

/-- The labels of the vtables, the `tls_index` and the round constants, each with its size. -/
def apartLabels : List (Label × Nat) := buildVtables ++ [(inTaskTlsIndexLabel, 16), (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.TranscriptTier.rcSize)]

/-- The labels of the tables and of `g_powers`' constant, each with its size. -/
def constLabels : List (Label × Nat) :=
  (buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables).map (fun t ↦ (t.1, t.2.length)) ++ [(gPowersConst, 16)]

omit [End] in
theorem label_apart (hF : HostFacts G C) {x y : Label × Nat} (hx : x.1 ∈ proveLabels ∧ x.2 ≤ 0x4000) (hy : y.1 ∈ proveLabels ∧ y.2 ≤ 0x4000) (hne : x.1 ≠ y.1) :
    Apart (addrOf x.1) x.2 (addrOf y.1) y.2 :=
  ImageWindows.inside_apart (r := (addrOf x.1, x.2)) (r' := (addrOf y.1, y.2)) (windows hF) hx.1 hy.1 hne ⟨_, hF.data _ hx.1, Nat.le_refl _, Nat.add_le_add_left hx.2 _⟩ ⟨_, hF.data _ hy.1, Nat.le_refl _, Nat.add_le_add_left hy.2 _⟩

omit [Host] [End] in
theorem labels_in : ∀ x ∈ apartLabels ++ constLabels, x.1 ∈ proveLabels ∧ x.2 ≤ 0x4000 := by heavy_decide

omit [Host] [End] in
theorem labels_ne : (apartLabels.Pairwise fun x y ↦ x.1 ≠ y.1) ∧ ∀ x ∈ constLabels, ∀ y ∈ apartLabels, x.1 ≠ y.1 := by heavy_decide

omit [End] in
/-- The regions `vt` and `rc` go from the read-only ones to the ones that are pairwise apart (the converse of `regionsRo_back`). -/
theorem regionsRo_split {σ : RtState} {m : MachineData} {fr vt ts : List (BitVec 64 × Nat)} {rc gp : BitVec 64 × Nat} (h : RegionsRo σ m S fr (vt ++ (ts ++ [rc, gp])))
    (hp : (vt ++ [rc]).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hx : ∀ t ∈ ts ++ [gp], ∀ r ∈ vt ++ [rc], Apart t.1 t.2 r.1 r.2) : RegionsRo σ m S (fr ++ (vt ++ [rc])) (ts ++ [gp]) := by
  have iv : ∀ t ∈ vt ++ [rc], t ∈ vt ++ (ts ++ [rc, gp]) := fun t ht ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    exact ht.imp id fun h ↦ .inr (.inl h)
  have it : ∀ t ∈ ts ++ [gp], t ∈ vt ++ (ts ++ [rc, gp]) := fun t ht ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    exact .inr (ht.imp id .inr)
  exact ⟨⟨fun r hr ↦ (List.mem_append.1 hr).elim (h.1.1 r) fun hr ↦ h.2.1 r (iv r hr), List.pairwise_append.2 ⟨h.1.2, hp, fun r hr t ht ↦ ProverAsm.Commit.X64.Apart.symm (h.2.2 t (iv t ht) r hr)⟩⟩,
    fun t ht ↦ h.2.1 t (it t ht), fun t ht r hr ↦ (List.mem_append.1 hr).elim (h.2.2 t (it t ht) r) (hx t ht r)⟩

/-- **`BuildPre`**, the precondition of the targets of `build`, holds at the start: on this host the vtables, the `tls_index` and the round constants are apart from each other and from the constants. -/
theorem build_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    BuildPre (wrt B) S σL 2 pE wE cellW tbP (scW C) proveBuildLoc argsK (mK G C) := by
  obtain ⟨⟨h, hL⟩, -⟩ := build_start_two (B := B) hF hT h8 hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA, hdet, h12, h13, h14, h⟩ := h
  have ev : ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] =
      apartLabels.map fun x ↦ (addrOf x.1, x.2) := by
    rw [apartLabels, List.map_append, List.append_assoc]
    rfl
  have ec : ProverAsm.Statement.tableRegions (buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) ++ [(addrOf gPowersConst, 16)] =
      constLabels.map fun x ↦ (addrOf x.1, x.2) := by
    rw [constLabels, List.map_append, List.map_map]
    rfl
  have iv : ∀ x ∈ apartLabels, x.1 ∈ proveLabels ∧ x.2 ≤ 0x4000 := fun x hx ↦ labels_in x (List.mem_append_left _ hx)
  have ic : ∀ x ∈ constLabels, x.1 ∈ proveLabels ∧ x.2 ≤ 0x4000 := fun x hx ↦ labels_in x (List.mem_append_right _ hx)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA.toAt hL, hdet hL, h12, h13, regionsRo_split h14 ?_ fun t ht r hr ↦ ?_, h⟩
  · rw [ev, List.pairwise_map]
    exact labels_ne.1.imp_of_mem fun hx hy hne ↦ label_apart hF (iv _ hx) (iv _ hy) hne
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (ec ▸ ht)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (ev ▸ hr)
    exact label_apart hF (ic x hx) (iv y hy) (labels_ne.2 x hx y hy)

end

end

#guard_axioms build_start_two
#guard_axioms build_pre_two

end ProverAsm.Witness.WriterStart
