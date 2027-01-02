import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCutBytes
import ProverX64V3Clmul.Runtime.Witness.Joint.States.LowStack
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCallTwo
import ProverAsm.Heavy

/-!
# `prove_execution` at its call of `prove_balance`, with two threads

**`bus_call_two`**: all clauses of `BusCall` (`Shim/ProveJoin/Rows/Exec.lean`) hold together at one state, with a ready pool of two threads whose second worker is there. The process is that of `BodyState.lean` with the bytes of
`BusCutBytes.lean`, on the input of `SmallInput.lean`. The library is `holeLib`, which is code on the host `host2`, with the prover's functions placed.

Of the clauses, `call` is the callee's whole precondition (`BalanceCall`), on the inputs where `prove_execution` has them: the sides' blocks in the `Layout`, the committed columns in the stack, the program's bytecode in the caller's
memory, the owners' `Vec`s in the frame.

**What it does not show**: that a run of the prover comes to this state. The state is built.
-/

namespace ProverAsm.Witness.BusCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.Bus.Balance (witness_bytecode_length witness_bytecode_zero tableSpans)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.LayoutHeap (toB)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.WriterStart (image_where)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Contract.Bus (pushTermsArms accumulateFormArms)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The call -/

/-- The registers of the call. -/
def regsE (W : Witness) : Reg64s := {
  rsp := 0x3FE488, rdi := 0x3FE670, rsi := ⟨sideP 0⟩, rdx := ⟨BitVec.ofNat 64 (sidesOf W.layout).1.length⟩, rcx := ⟨sideP 1⟩,
  r8 := ⟨BitVec.ofNat 64 (sidesOf W.layout).2.1.length⟩, r9 := ⟨sideP 2⟩, rbx := ⟨aSpans⟩ }

/-- What the call only reads: the `Layout`, the owners' `Vec`s, the program, and the blocks of the `Layout`, of the columns, of the spans, the slices and the owners. -/
def inR : List (BitVec 64 × Nat) := [(fA 1896, 208), (fA 1264, 72), (0x101000#64, 256)] ++ (layB.map toB ++ ((aQ, 409600) :: (List.range 63).map (fun i ↦ (colP i, 0x40000)) ++ moreB))

/-- **The arguments.** -/
def argsE (W : Witness) (ps : ProverState) (sp : Sponge) : BalanceArgs := ⟨W.layout, colsP W, bufsP W, InRegions inR, psC ps sp⟩

/-- What the call writes: the stack arguments, the result, the `ProverState` and the proof. -/
def rsE : List (BitVec 64 × Nat) := [(fA 0, 64), (fA 480, 120), (fA 960, 288), (aProof, 248)]

/-- The sides' blocks. -/
def blkE : List (BitVec 64 × Nat) := [(sideP 0, 40 * sides0.1.length), (sideP 1, 40 * sides0.2.1.length), (sideP 2, 40 * sides0.2.2.length)]

theorem blk_ok : (∀ r ∈ blkE, 0 < r.2 ∧ r ∈ layB.map toB) ∧ blkE.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by unfold Apart; decide +kernel

theorem rs_ok : (∀ r ∈ rsE, 0 < r.2 ∧ ((0x3FE490 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FEBF8) ∨ r = (aProof, 248))) ∧ rsE.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by unfold Apart; decide +kernel

theorem readsE : ∀ v ∈ vtB, (v.1, vtableCall + 8) ∈ proveImageAll.reads := by decide +kernel

theorem tablesPos : ∀ t ∈ balanceRodata, 0 < t.2.length := by decide +kernel

/-- Where a byte of the inputs is. -/
theorem in_at {q : BitVec 64} (h : InRegions inR q) : ((0x100000 ≤ q.toNat ∧ q.toNat < 0x400000) ∨ InRegions ownD q) ∧
    ((0x101000 ≤ q.toNat ∧ q.toNat < 0x101100) ∨ (0x3FE980 ≤ q.toNat ∧ q.toNat < 0x3FE9C8) ∨ (0x3FEBF8 ≤ q.toNat ∧ q.toNat < 0x3FECC8) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x101722E0) ∨
      (0x102835d0 ≤ q.toNat ∧ q.toNat < 0x11246000)) := by
  obtain ⟨r, hr, hq⟩ := h
  rcases List.mem_append.1 hr with hr | hr
  · have := (show ∀ r ∈ [(fA 1896, 208), (fA 1264, 72), (0x101000#64, 256)], (0x101000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x101100) ∨ (0x3FE980 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FE9C8) ∨
      (0x3FEBF8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FECC8) by decide +kernel) r hr
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
    omega
  rcases List.mem_append.1 hr with hr | hr
  · have := toB_at hr
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
    exact ⟨.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩, by omega⟩
  · have := (show ∀ r ∈ (aQ, 409600) :: (List.range 63).map (fun i ↦ (colP i, 0x40000)) ++ moreB, r ∈ regsR ++ moreB ∧ ((0x10100760 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x101722E0) ∨
      (0x102835d0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x11246000)) by decide +kernel) r hr
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
    refine ⟨.inr ⟨r, ?_, hq⟩, by omega⟩
    unfold ownD ownC
    rw [List.append_assoc]
    exact List.mem_append_right _ (by assumption : r ∈ regsR ++ moreB ∧ _).1

theorem rs_at {q : BitVec 64} (h : InRegions rsE q) : (0x3FE490 ≤ q.toNat ∧ q.toNat < 0x3FE980) ∨ (0x10282eb0 ≤ q.toNat ∧ q.toNat < 0x10282fa8) := by
  obtain ⟨r, hr, hq⟩ := h
  have := (show ∀ r ∈ rsE, (0x3FE490 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FE980) ∨ (0x10282eb0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10282fa8) by decide +kernel) r hr
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
  omega

theorem filterD : (ownD.filter fun c ↦ c.1 = aQ ∨ c.1 = aZ) = [(aQ, 409600), (aZ, 384)] := by
  unfold ownD
  rw [List.filter_append, filter_own]
  decide +kernel

/-- Bytes of an input are there in each memory with the same inputs. -/
theorem inMore {d d' : DataMem} (hd : ∀ p, InRegions inR p → d'.get? p = d.get? p) {a : BitVec 64} {n : Nat} {bs : List UInt8} (h : HoldsAt d a bs) (hl : bs.length = n) (hr : (a, n) ∈ inR) : HoldsAt d' a bs := fun i hi ↦ by
  rw [hd _ ⟨_, hr, ProverAsm.Runtime.inRange_add (by rw [← hl] ; exact hi)⟩]
  exact h i hi

theorem out_rs : ∀ r ∈ rsE, LowStack.Out sizesD r := fun r hr ↦ by
  obtain ⟨h0, h⟩ := rs_ok.1 r hr
  rcases h with h | rfl
  · exact ⟨⟨r, ⟨h0, .inl (by omega)⟩, Nat.le_refl _, Nat.le_refl _⟩, h0, .inr h.1⟩
  · refine ⟨⟨_, ⟨h0, .inr ?_⟩, Nat.le_refl _, Nat.le_refl _⟩, h0, .inr (by decide)⟩
    rw [show blocksAt 0x10100750 sizesD = ownD from ownD_eq]
    exact List.mem_append_left _ (List.mem_append_right _ (by simp [takenB]))

theorem out_blk : ∀ r ∈ blkE, LowStack.Out sizesD r := fun r hr ↦ by
  obtain ⟨h0, h⟩ := blk_ok.1 r hr
  refine ⟨⟨r, ⟨h0, .inr ?_⟩, Nat.le_refl _, Nat.le_refl _⟩, h0, .inr (by have := toB_at h; omega)⟩
  rw [show blocksAt 0x10100750 sizesD = ownD from ownD_eq]
  exact List.mem_append_left _ (List.mem_append_left _ h)

/-! ## The words of the frame -/

section
variable {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

/-- The blocks that the frame names. -/
def liveE (d : DataMem) : LiveBlocks := ⟨aSpans, aSlices, [(ownP 0, 1536), (ownP 1, 1536), (ownP 2, 1536)], colsB, layC d, L1⟩

/-- **The words of the frame**, in each memory with the bytes, where the blocks are held. `others`: the blocks that are freed on their own. -/
theorem live_at [Kraken.Labels] {own others : List (BitVec 64 × Nat)} {dx : DataMem} {M : MachineData} {a : BalanceArgs} (V : Vals W z ps sp q) (H : InMem d W z ps q) (F : InLive d W) (hM : M.dmem = d) (ha : a.cols = colsP W ∧ a.colBufs = bufsP W)
    (hown : ∀ c ∈ ownD, c ∈ own) (ho : others.Nodup ∧ ∀ c ∈ others, c ∉ (liveE d).all 210) : LiveWords own others sInput W a (mxC dx) (liveE d) M := by
  have h := V.honest
  have ncol : a.cols.length = 210 := by rw [ha.1]; exact (colsP_ok h).1
  have hk : W.rows.getD opKeccak 0 = 0 := by rw [rows_of h]; rfl
  obtain ⟨l1, l2, l3, -⟩ := layoutMem h
  have at' : ∀ {i : Nat} {e : Ent}, (liveF W)[i]? = some e → HoldsAt d e.1 e.2.2 := fun hi ↦ F _ (List.mem_of_getElem? hi)
  have wd : ∀ {i o v : Nat}, (liveF W)[i]? = some (fA o, 8, w v) → v < 2 ^ 64 → WordAt d (fA o) 8 v := fun hi hv ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Witness.Commit.usizeAt_of (at' hi) hv)
  have oh := at' (i := 3) (e := (fA 1264, 72, ownHdrD W)) rfl
  subst hM
  exact {
    spans := by
      rw [xf_eq]
      exact ⟨wd (i := 0) (v := aSpans.toNat) rfl (by decide), spans_in (at' (i := 4) (e := (aSpans, 96, spanWs.flatMap w)) rfl)⟩
    slices := by
      rw [xf_eq, xf_eq, ncol, ha.1, ha.2]
      exact ⟨wd (i := 1) (v := aSlices.toNat) rfl (by decide), wd (i := 2) rfl (by decide), cols_in V (at' (i := 5) (e := (aSlices, 3360, slicesD W)) rfl) (big H (e := (aQ, 409600, q.flatMap K.toBytes)) 0 rfl) fun _ hi ↦ col_at H h hi⟩
    aligned := show aSlices.toNat % 8 = 0 by decide
    owners := by
      have inner : ∀ s < 3, vecFree M.dmem (fA (1264 + 24 * s)) = [ownP s] := fun s hs ↦ by
        obtain ⟨⟨-, -, g1, -⟩, g0⟩ := own_vec h oh hs
        rw [fo] at g0 g1
        have k0 : fieldOf M.dmem (fA (1264 + 24 * s)) 0 = 64 := fieldOf_of_usizeAt (by rw [show off (fA (1264 + 24 * s)) (8 * 0) = fA (1264 + 24 * s) from BitVec.add_zero _]; exact g0)
        have k1 : fieldOf M.dmem (fA (1264 + 24 * s)) 1 = (ownP s).toNat := fieldOf_of_usizeAt g1
        unfold vecFree ptrOf
        rw [k0, k1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl
      simp only [xf_eq]
      show [ownP 0, ownP 1, ownP 2] = [0, 1, 2].flatMap fun s ↦ vecFree M.dmem (fA (1264 + 24 * s))
      simp only [List.flatMap_cons, List.flatMap_nil, inner 0 (by decide), inner 1 (by decide), inner 2 (by decide)]
      rfl
    columns := by rw [xf_eq, xf_eq]; exact columns_at H h
    virtual := fun i hi hp ↦ by
      rw [ncol] at hi
      rw [ha.2]
      obtain ⟨h1, h2, e⟩ := virt_buf V hi hp
      have hm : ∀ j < 63, (colP j, 0x40000) ∈ colsB := by decide +kernel
      refine ⟨⟨0x40000, ?_⟩, fun j hj hp' he ↦ ?_⟩
      · show ((bufsP W).getD i 0, 0x40000) ∈ colsB
        rw [e]
        exact hm _ (by omega)
      · obtain ⟨h1', h2', e'⟩ := virt_buf V (i := j) (by omega) hp'
        have he : (bufsP W).getD j 0 = (bufsP W).getD i 0 := he
        rw [e, e'] at he
        have := congrArg BitVec.toNat he
        rw [colP_at (by omega), colP_at (by omega)] at this
        omega
    layout := by rw [xf_eq]; exact ⟨layout_at H, l1, l2, l3, height1⟩
    shape := by rw [xf_eq, xf_eq, xf_eq, hk]; exact ⟨wordAt H (by decide +kernel), wordAt H (by decide +kernel), wordAt H (by decide +kernel)⟩
    input := fun p hp ↦ by
      rw [xf_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact wordAt H (by decide +kernel)
    result := by rw [xf_eq]; exact wordAt H (v := 0x102000) (by decide +kernel)
    held := by
      rw [ncol]
      have hall : (liveE M.dmem).all 210 = moreB ++ (colsB ++ layC M.dmem) := rfl
      have hc : ∀ c ∈ colsB, c ∈ ownC := fun c h ↦ List.mem_append_right _ (cols_ok.2.2.1 c h).1
      have old : ∀ c ∈ colsB ++ layC M.dmem, c ∈ ownC := fun c hx ↦ (List.mem_append.1 hx).elim (hc c) fun h ↦ (lay_mem_at H h).1
      have new : ∀ c ∈ moreB, c ∉ ownC := fun c hx hy ↦ by have := moreB_ok.2.1 c hx; have := ownC_le c hy; omega
      refine ⟨fun c hx ↦ hown c ?_, ?_, ho⟩
      · rw [hall] at hx
        exact (List.mem_append.1 hx).elim (List.mem_append_right _) fun h ↦ List.mem_append_left _ (old c h)
      · rw [hall]
        refine List.nodup_append'.2 ⟨moreB_ok.2.2, List.nodup_append'.2 ⟨cols_ok.1, (lay_perm H).nodup_iff.2 (nodup_of layB_apart fun b hb ↦ own_pos (List.mem_append_left _ hb)), fun c hx hy ↦ ?_⟩, fun c hx hy ↦ new c hx (old c hy)⟩
        have := (cols_ok.2.2.1 c hx).2.1
        have := (lay_mem_at H hy).2
        omega }

theorem colsA_E (W : Witness) (ps : ProverState) (sp : Sponge) : (argsE W ps sp).colsA = W.cols := by
  show ((W.cols.toList.map (·.toList)).map List.toArray).toArray = W.cols
  rw [List.map_map, show (List.toArray ∘ fun c : Array K ↦ c.toList) = id from rfl, List.map_id]

/-- **The columns are views.** -/
theorem views_at {own : List (BitVec 64 × Nat)} (V : Vals W z ps sp q) (ho : ∀ c ∈ ownD, c ∈ own) : Views own W aQ (argsE W ps sp) := by
  have h := V.honest
  have e1 : (bufsP W).length = 210 := by unfold bufsP; rw [List.length_map, List.length_range]
  refine ⟨e1.trans (places_len h).symm, (colsP_ok h).1.trans (places_len h).symm, fun i hi ↦ ?_⟩
  have hi : i < 210 := by rw [← e1]; exact hi
  show match W.layout.placements.getD i none with | some p => (bufsP W).getD i 0 = off aQ (8 * p.index) | none => ProverAsm.Contract.Prove.Cut.Held own ((bufsP W).getD i 0) (8 * ((colsP W).getD i []).length)
  rw [bufs_get hi]
  have hl := col_le h i
  rcases buf_at V hi with ⟨p, hp, e, -⟩ | ⟨hp, h1, h2, e⟩
  · rw [hp]; exact e
  · rw [hp, e]
    refine .inr ⟨(colP (i - 116), 0x40000), ho _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i - 116, List.mem_range.2 (by omega), rfl⟩)))))), rfl, ?_⟩
    dsimp only
    omega

/-- The blocks that the frame names are among those of this cut. -/
theorem live_le (H : InMem d W z ps q) : ∀ c ∈ (liveE d).all 210, c ∈ ownD ∧ c.1.toNat ≤ 0x11245980 := fun c hx ↦ by
  rcases List.mem_append.1 (show c ∈ moreB ++ (colsB ++ layC d) from hx) with h | h
  · have := (show ∀ r ∈ moreB, r.1.toNat ≤ 0x11245980 by decide +kernel) c h
    exact ⟨List.mem_append_right _ h, this⟩
  have h : c ∈ ownC := (List.mem_append.1 h).elim (fun h ↦ List.mem_append_right _ (cols_ok.2.2.1 c h).1) fun h ↦ (lay_mem_at H h).1
  have := ownC_le c h
  exact ⟨List.mem_append_left _ h, by omega⟩

/-- The blocks that the opening takes are none of those that the frame names. -/
theorem tak_off (H : InMem d W z ps q) : ∀ c ∈ takP, c ∉ (liveE d).all 210 := fun c hx hy ↦ by
  have hx' := cols_ok.2.2.2 c hx
  rcases List.mem_append.1 (show c ∈ moreB ++ (colsB ++ layC d) from hy) with hy | hy
  · have := moreB_ok.2.1 c hy
    have := ownC_le c (List.mem_append_right _ hx'.1)
    omega
  rcases List.mem_append.1 hy with hy | hy
  · exact (cols_ok.2.2.1 c hy).2.2 hx
  · have := (lay_mem_at H hy).2
    omega

end

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {ret S : Nat}

/-- **The state**, on the values `V`. -/
structure Now (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (ret : Nat) : Prop where
  vals : Vals W z ps sp q
  proc : Proc G C σ d W sizesD ownD (restD W z ps sp q ret)

/-- The memory. -/
abbrev dmE (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (ret : Nat) : DataMem := dmB d W (restD W z ps sp q ret)

/-- **The machine at the callee's entry.** -/
abbrev mE (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (ret : Nat) : MachineData := mB (regsE W) (dmE d W z ps sp q ret)

variable (P : Now G C σ d W z ps sp q ret)
include P

theorem Now.inMem : InMem (dmE d W z ps sp q ret) W z ps q := fun _ he ↦ P.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem Now.inTr : InTr (dmE d W z ps sp q ret) sp 248 aProof 248 := fun _ he ↦ P.proc.holds (List.mem_append_left _ (List.mem_append_left _ he))

theorem Now.inLive : InLive (dmE d W z ps sp q ret) W := fun _ he ↦ P.proc.holds (List.mem_append_right _ (List.mem_cons_of_mem _ he))

theorem Now.more {e : Ent} (i : Nat) (h : (moreE W ret)[i]? = some e) : HoldsAt (dmE d W z ps sp q ret) e.1 e.2.2 := P.proc.holds (List.mem_append_right _ (List.mem_of_getElem? h))

theorem Now.low (hS : S ≤ 0x1FF480) : LowStack.At G C S σ d sizesD (progE W ++ restD W z ps sp q ret) (mgC (dmE d W z ps sp q ret)) (mE d W z ps sp q ret) := ⟨P.proc.now, rfl, rfl, hS⟩

theorem Now.argWord (k n : Nat) (hk : k < 9) (hn : (argsD W ret)[k]? = some n) (hw : n < 2 ^ 64) : stackArg (mE d W z ps sp q ret) k = n := by
  have hs := P.more 0 (e := (0x3FE488#64, 72, (argsD W ret).flatMap w)) rfl
  have hk' : k < (argsD W ret).length := hk
  rw [List.getElem?_eq_getElem hk'] at hn
  exact ProverAsm.Witness.LayoutBuild.wordOf_ws hs k n hk' rfl (Option.some.inj hn) hw

/-- **The inputs**, in each memory with their bytes. -/
theorem Now.inputsAt {d' : DataMem} (hd : ∀ p, InRegions inR p → d'.get? p = (dmE d W z ps sp q ret).get? p) : (argsE W ps sp).InputsAt (mE d W z ps sp q ret) d' := by
  have V := P.vals
  have h := V.honest
  have H := P.inMem
  obtain ⟨n1, n2, n3⟩ := side_small h
  have lens := more_len (ret := ret) h
  have hm : ∀ {r : BitVec 64 × Nat}, r ∈ (aQ, 409600) :: (List.range 63).map (fun i ↦ (colP i, 0x40000)) ++ moreB → r ∈ inR := fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  have mo : ∀ {i : Nat} {e : Ent}, (moreE W ret)[i]? = some e → (e.1, e.2.1) ∈ inR → HoldsAt d' e.1 e.2.2 := fun hi hr ↦ inMore hd (P.more _ hi) (lens _ (List.mem_of_getElem? hi)) hr
  have hlay : ∀ p, InRange (fA 1896) 208 p ∨ InRegions (ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks L1 (dmE d W z ps sp q ret) (fA 1896)) p → d'.get? p = (dmE d W z ps sp q ret).get? p := fun p hp ↦ hd p (by
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact ⟨_, List.mem_append_left _ List.mem_cons_self, hp⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_append_left _ ((lay_perm H).subset hb)), hp⟩)
  obtain ⟨⟨p0, v0, b0⟩, ⟨p1, v1, b1⟩, ⟨p2, v2, b2⟩⟩ := sides_at H h (fun b hb ↦ by have := toB_at hb; unfold NoWrap; omega) hlay
  have hL : HoldsAt d' (fA 1896) ((ProverAsm.Witness.LayoutHeap.layoutW hp0 L1).flatMap w) :=
    inMore hd (lay_holds H).1 ((ProverAsm.Witness.LayoutBuild.length_ws _).trans (by rw [ProverAsm.Witness.LayoutHeap.layoutW_length])) (List.mem_append_left _ List.mem_cons_self)
  have hQ : HoldsAt d' aQ (q.flatMap K.toBytes) := inMore hd (big H (e := (aQ, 409600, q.flatMap K.toBytes)) 0 rfl) ((length_ks _).trans (by rw [V.len])) (hm List.mem_cons_self)
  have hC : ∀ i < 63, KsAt d' (colP i) (colL W (116 + i)) := fun i hi ↦ by
    obtain ⟨k1, k2⟩ := col_at H h hi
    have hl := colL_le h (116 + i)
    refine ⟨k1, fun j hj ↦ ?_⟩
    have hj' : j < 0x40000 := by rw [length_ks] at hj; omega
    rw [hd _ ⟨(colP i, 0x40000), hm (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))), ProverAsm.Runtime.inRange_add hj'⟩]
    exact k2 j hj
  unfold BalanceArgs.InputsAt
  refine ⟨?_, ?_, ?_, ?_, ?_, P.argWord 1 (sidesOf W.layout).2.2.length (by decide) rfl (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [side_eq hL (s := 0) (by decide) v0] at b0; exact b0
  · show (BitVec.ofNat 64 (sidesOf W.layout).1.length).toNat = (sidesOf W.layout).1.length
    rw [BitVec.toNat_ofNat]; omega
  · rw [side_eq hL (s := 1) (by decide) v1] at b1; exact b1
  · show (BitVec.ofNat 64 (sidesOf W.layout).2.1.length).toNat = (sidesOf W.layout).2.1.length
    rw [BitVec.toNat_ofNat]; omega
  · rw [side_eq hL (s := 2) (by decide) v2] at b2; exact b2
  · rw [P.argWord 2 aSlices.toNat (by decide) rfl (by decide)]
    exact cols_in V (mo (i := 6) (e := (aSlices, 3360, slicesD W)) rfl (hm (by simp [moreB]))) hQ hC
  · rw [P.argWord 3 210 (by decide) rfl (by decide)]; exact (colsP_ok h).1.symm
  · rw [P.argWord 4 0x101000 (by decide) rfl (by decide)]
    obtain ⟨-, -, k1, k2⟩ := code_at H h
    refine ⟨k1, inMore hd (n := 256) (bs := W.layout.bytecode.flatMap K.toBytes) k2 ((length_ks _).trans (by rw [h.code_length])) (List.mem_append_left _ (by simp))⟩
  · rw [P.argWord 5 32 (by decide) rfl (by decide)]; exact h.code_length.symm
  · rw [P.argWord 6 (0x3FE490 + 1264) (by decide) rfl (by decide)]
    refine owners_in h (mo (i := 4) (e := (fA 1264, 72, ownHdrD W)) rfl (List.mem_append_left _ (by simp))) fun s hs ↦ ?_
    obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · exact mo (i := 7) (e := (ownP 0, 1536, ownDataD W 0)) rfl (hm (by simp [moreB]))
    · exact mo (i := 8) (e := (ownP 1, 1536, ownDataD W 1)) rfl (hm (by simp [moreB]))
    · exact mo (i := 9) (e := (ownP 2, 1536, ownDataD W 2)) rfl (hm (by simp [moreB]))
  · rw [P.argWord 7 aSpans.toNat (by decide) rfl (by decide)]
    exact spans_in (mo (i := 5) (e := (aSpans, 96, spanWs.flatMap w)) rfl (hm (by simp [moreB])))

/-! ## The precondition of `prove_balance` -/

omit P [End] in
theorem fix_ro : ∀ r ∈ roB, Fix r := fun r hr ↦ by
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨Nat.succ_pos _, tls_fixed oodIndex_mem.1⟩
      · exact ⟨Nat.succ_pos _, tls_fixed oodIndex_mem.2⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      exact ⟨tablesPos t ht, table_fixed (tablesB t ht)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨show 0 < 192 by decide, table_fixed ProverAsm.Witness.TwoState.rc_table⟩
    · exact ⟨show 0 < 4 * pushTermsArms.length by decide, jump_fixed jumpsB.1⟩
    · exact ⟨show 0 < 4 * accumulateFormArms.length by decide, jump_fixed jumpsB.2⟩

omit P [End] in
theorem fix_vt : ∀ r ∈ vtableRegions (dispatchVtables vtB), Fix r := fun r hr ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
  exact ⟨Nat.succ_pos _, read_fixed (l := (v.1, vtableCall + 8)) (readsE v hv)⟩

theorem Now.psPre : PsPre (held σ) (fA 960) (psC ps sp) (dmE d W z ps sp q ret) :=
  ps_at P.inMem P.vals P.inTr (P.proc.live.2 (.inl (List.mem_append_left _ (List.mem_append_right _ (by simp [takenB]))))) (P.proc.mapped (by decide)) (P.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1

theorem Now.pools (t : Label × List UInt8) (ht : t ∈ balancePools) : (addrOf t.1).toNat % 8 = 0 := by
  have hl : t.1 ∈ ProverAsm.Witness.ImageWindows.proveLabels := ProverAsm.Witness.TwoState.table_label (tablesB t (stackPools_mem t ht))
  obtain ⟨e, -, -⟩ := ProverAsm.Witness.TwoState.part_at P.proc.hF hl (o := 0) (n := 0) (by decide)
  rw [BitVec.add_zero] at e
  rw [e]
  unfold ProverAsm.Witness.ImageWindows.idxAddr
  omega

/-- What the clauses ask of a byte of the inputs. -/
theorem Now.inByte (hS : S ≤ 0x1FF480) {p : BitVec 64} (hp : InRegions inR p) : Ok C 0x400000 σ (mgC (dmE d W z ps sp q ret)) p ∧ p ≠ tbP + addrOf inTaskDtpoffLabel ∧ ¬ InRegions rsE p ∧ ¬ scratchRet (mE d W z ps sp q ret) S p := by
  obtain ⟨h1, h2⟩ := in_at hp
  obtain ⟨o, h3, -⟩ := P.proc.ok h1
  refine ⟨o, h3, fun hr ↦ ?_, fun hx ↦ (P.low hS).stackAt hx ?_⟩
  · have := rs_at hr
    omega
  · unfold LowStack.Far
    omega

theorem Now.pre (hS : S ≤ 0x1FF480) : BalancePre ProverAsm.Witness.States.holeLib S (held σ) 2 pE wE cellW (scW C) (argsE W ps sp) (mE d W z ps sp q ret) := by
  have h := P.vals.honest
  have L := P.low hS
  have B := P.proc.now
  have rTab : ∀ r ∈ tableRegions balanceRodata, r ∈ roB := fun r h ↦ List.mem_append_left _ (List.mem_append_right _ h)
  have rRc : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ roB := List.mem_append_right _ List.mem_cons_self
  have sub : ∀ r ∈ [(fA 480, 120), (fA 960, 288), (aProof, 248)], r ∈ rsE := fun r hr ↦ List.mem_cons_of_mem _ hr
  have hro : RegionsRo (held σ) (mE d W z ps sp q ret) S (rsE ++ [itR]) roB := L.regionsRo out_rs rs_ok.2 fix_ro
  have kinds : ∀ r ∈ rsE ++ [itR] ++ roB, LowStack.Out sizesD r ∨ r = itR ∨ (Fix r ∧ r ∈ roB) := fun r hr ↦ by
    rcases List.mem_append.1 hr with hr | hr
    · exact (List.mem_append.1 hr).imp (out_rs r) fun h ↦ .inl (List.mem_singleton.1 h)
    · exact .inr (.inr ⟨fix_ro r hr, hr⟩)
  have kind : ∀ r ∈ rsE ++ [itR] ++ roB, LowStack.Out sizesD r ∨ r = itR ∨ Fix r := fun r hr ↦ (kinds r hr).imp_right (Or.imp_right (·.1))
  have jump : ∀ {j : Label × List Label}, j ∈ proveImageAll.jumps → JumpTab (dmE d W z ps sp q ret) j.1 j.2.length fun i ↦ j.2.getD i "" := fun {j} hj i hi ↦ by
    obtain ⟨v, h1, h2⟩ := B.file.jump j hj i hi
    refine ⟨v, h1, ?_⟩
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact h2
  unfold BalancePre
  dsimp only
  rw [P.argWord 8 (0x3FE490 + 960) (by decide) rfl (by decide)]
  refine ⟨rfl, show (0x3FE488#64).toNat % 16 = 8 by decide, L.rt, B.ready, P.proc.mapped (a := fA 480) (by decide), P.proc.mapped (a := fA 0) (by decide), P.inputsAt fun _ _ ↦ rfl, fun d' hd ↦ P.inputsAt hd, witness_bytecode_length h.witness,
    witness_bytecode_zero h.witness, ?_, P.psPre, ⟨L.tables fun t ht ↦ ⟨tablesB t ht, tablesPos t ht⟩, fun q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩ ↦ ?_⟩,
    B.vtables fun v hv ↦ ⟨slotsB v hv, read_fixed (l := (v.1, vtableCall + 8)) (readsE v hv)⟩, ?_, L.scratch fun r hr ↦ .inl (out_rs r (sub r hr)), L.panic fun r hr ↦ kind r ?_, B.rodata fun r hr ↦ ?_, hro, B.rodata fun r hr ↦ .inl (fix_ro r hr).2,
    L.scratch fun r hr ↦ kind r hr, L.regsOff, L.shared kinds, B.index oodIndex_mem.1, B.index oodIndex_mem.2, B.inTask, jump jumpsB.1, jump jumpsB.2, fun p hp ↦ ?_⟩
  · show 5 ≤ (colsP W).length
    rw [(colsP_ok h).1]
    decide
  · have h1 := L.far (.inr (.inr (fix_ro r (rTab r hr)))) hq
    have h2 := image_where P.proc.hF (List.mem_append_left _ (fix_ro r (rTab r hr)).2) hq
    have h3 := rs_at ⟨r', sub r' hr', hq'⟩
    omega
  · exact ⟨fun r hr ↦ hro.1.1 r (List.mem_append_left _ (sub r hr)), (List.pairwise_cons.1 rs_ok.2).2⟩
  · rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ (sub r hr))
      · exact List.mem_append_right _ (rTab r hr)
    · obtain rfl := List.mem_singleton.1 hr
      exact List.mem_append_right _ rRc
  · rcases List.mem_append.1 hr with hr | hr
    · exact .inl (fix_ro r (rTab r hr)).2
    · simp only [busShared, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inr rfl
      · exact .inl (fix_ro _ rRc).2
  · obtain ⟨o, -, h1, h2⟩ := P.inByte hS hp
    exact ⟨fun ⟨r, hr, hq⟩ ↦ h1 ⟨r, sub r hr, hq⟩, o.own, o.regs, fun hx ↦ h2 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)), o.mapped⟩

theorem Now.inputs (hS : S ≤ 0x1FF480) : BalanceInputs ProverAsm.Witness.States.holeLib S (held σ) (argsE W ps sp) (mE d W z ps sp q ret) := by
  have h := P.vals.honest
  have L := P.low hS
  have a8 := P.argWord 8 (0x3FE490 + 960) (by decide) rfl (by decide)
  have ers : preRs (mE d W z ps sp q ret) (argsE W ps sp) = rsE := by unfold preRs; rw [a8]; rfl
  have rTab : ∀ r ∈ tableRegions balanceRodata, Fix r := fun r h ↦ fix_ro r (List.mem_append_left _ (List.mem_append_right _ h))
  have ncol : (colsP W).length = 210 := (colsP_ok h).1
  exact {
    df := rfl
    align := show (0x3FE488#64).toNat % 16 = 8 by decide
    rt := ProverAsm.Contract.Bus.Balance.loose_pre L.rt
    result := P.proc.mapped (a := fA 480) (by decide)
    top := show (0x3FE488#64).toNat + 72 ≤ 2 ^ 64 by decide
    args := P.proc.mapped (a := fA 0) (by decide)
    ps := by rw [a8]; exact P.psPre
    regions := by
      rw [ers]
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.regionsRo' out_rs rs_ok.2 (ts := [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) fun t ht ↦ by
        obtain rfl := List.mem_singleton.1 ht; exact fix_ro _ (List.mem_append_right _ List.mem_cons_self)
      exact ⟨fun r hr ↦ (List.mem_append.1 hr).elim (r1 r) (r3 r), List.pairwise_append.2 ⟨r2, List.pairwise_singleton _ _, fun r hr t ht ↦ Or.symm (r4 t ht r hr)⟩⟩
    inputsAt := P.inputsAt fun _ _ ↦ rfl
    stable := fun d' hd ↦ P.inputsAt hd
    bounded := h.bounded
    len := witness_bytecode_length h.witness
    columns := show 5 ≤ (colsP W).length by rw [ncol]; decide
    built := by rw [show (argsE W ps sp).cols.length = 210 from ncol]; exact h.built
    tables := L.tables fun t ht ↦ ⟨tablesB t ht, tablesPos t ht⟩
    regionsRo := by
      rw [ers, show balanceBlocks (mE d W z ps sp q ret) (argsE W ps sp) = blkE by unfold balanceBlocks blkE; rw [show (argsE W ps sp).L = W.layout from rfl, h.sides]; rfl]
      refine L.regionsRo' (fun r hr ↦ (List.mem_append.1 hr).elim (out_rs r) (out_blk r)) (List.pairwise_append.2 ⟨rs_ok.2, blk_ok.2, fun r hr r' hr' ↦ ?_⟩) rTab
      have h2 := toB_at (blk_ok.1 r' hr').2
      rcases (rs_ok.1 r hr).2 with h1 | rfl
      · exact .inl (by omega)
      · exact .inr (Nat.le_trans h2.2 (by decide))
    pools := P.pools
    spansWrap := by rw [P.argWord 7 aSpans.toNat (by decide) rfl (by decide)]; unfold NoWrap; decide
    ownersWrap := by rw [P.argWord 6 (0x3FE490 + 1264) (by decide) rfl (by decide)]; unfold NoWrap; decide
    apart := fun p hp ↦ by
      obtain ⟨o, -, h1, h2⟩ := P.inByte hS hp
      rw [ers]
      exact ⟨h1, o.own, h2, o.mapped⟩ }

/-- The bytecode's words are in none of the constants, vtables and `tls_index`es that `mle_eval_par` and the threads read. -/
theorem Now.code_ro {q : BitVec 64} (hq : InRange 0x101000#64 (8 * 32) q) :
    ¬ InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))) q ∧ ¬ ThreadRo q := by
  have hq := ProverAsm.Runtime.LibcWitness.rgN (A := 0x101000) hq (by decide)
  refine ⟨fun ⟨r, hr, hx⟩ ↦ ?_, fun ht ↦ by
    obtain ⟨r, hr, hx⟩ := WarmProve.ro_fixed ht
    have := image_where P.proc.hF (List.mem_append_left _ hr) hx
    omega⟩
  have st : Fix r := by
    rcases List.mem_append.1 hr with hr | hr
    · exact fix_ro r (List.mem_append_left _ hr)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      refine ⟨Nat.succ_pos _, read_fixed (l := (v.1, vtableCall + 8)) (readsE v ?_)⟩
      simp only [List.mem_append] at hv ⊢
      tauto
  have := image_where P.proc.hF (List.mem_append_left _ st.2) hx
  omega

/-- **The callee's whole precondition.** -/
theorem Now.call (hS : S ≤ 0x1FF480) : BalanceCall ProverAsm.Witness.States.holeLib S (held σ) 2 pE wE tbP cellW (scW C) (argsE W ps sp) (mE d W z ps sp q ret) := by
  have h := P.vals.honest
  have L := P.low hS
  have B := P.proc.now
  exact {
    pre := P.pre hS
    inputs := P.inputs hS
    tbs := WarmProve.tb_eq.symm
    honest := ⟨_, _, _, W, h.witness, rfl, colsA_E W ps sp⟩
    vtables := by
      rw [P.argWord 8 (0x3FE490 + 960) (by decide) rfl (by decide)]
      unfold VtablesOff
      exact ⟨L.regionsRo' out_rs rs_ok.2 fix_vt, B.rodata fun r hr ↦ .inl (fix_vt r hr).2, L.scratch fun r hr ↦ .inr (.inr (fix_vt r hr))⟩
    threads := by unfold FewThreads; decide
    proof := by show ps.proof.length < 2 ^ 32; rw [P.vals.proof]; decide
    inputsOff := fun p hp ↦ have h := P.inByte hS hp; ⟨h.1.work, h.2.1⟩
    inputsGot := fun p hp ↦ (P.inByte hS hp).1.got
    vtablesOff := fun p ⟨r, hr, hp⟩ ↦ ⟨(B.fix_ok (fix_vt r hr).2 hp).work, fun e ↦ by
      have h1 := image_where P.proc.hF (List.mem_append_left _ (fix_vt r hr).2) hp
      have h2 := ProverAsm.Witness.WriterStart.task_at P.proc.hF ProverAsm.Witness.WriterStart.task_self
      rw [← e] at h2
      omega⟩
    bytecode := by rw [P.argWord 4 0x101000 (by decide) rfl (by decide)]; decide
    bytecodeRo := fun q hq ↦ P.code_ro (by rw [P.argWord 4 0x101000 (by decide) rfl (by decide), show (argsE W ps sp).L.bytecode.length = 32 from h.code_length] at hq; exact hq)
    hole := B.hole
    rcOff := ProverAsm.Witness.BusTwo.objects_apart (x := (inTaskTlsIndexLabel, 16)) (y := (_, ProverAsm.Statement.TranscriptTier.rcSize)) P.proc.hF ⟨ProverAsm.Witness.TwoState.tls_label oodIndex_mem.1, by decide⟩ ⟨ProverAsm.Witness.TwoState.table_label ProverAsm.Witness.TwoState.rc_table, by decide⟩ (by decide +kernel) }

/-! ## The state -/

end

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

/-- The return address, as a word. -/
abbrev retW (cd : Nat) : Nat := (Host.addrOf (cd + (balanceCall + 1))).toBitVec.toNat

/-- **All clauses of `BusCall` hold at the state.** -/
theorem Now.busCall (cd : Nat) (P : Now G C σ d W z ps sp q (retW cd)) : BusCall cd sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) W z ps (held σ) 2 pE wE (scW C)
    ownD (argsE W ps sp) aQ q ⟨aEv, aTb, aNodes⟩ aZ ⟨mE d W z ps sp q (retW cd), Kraken.label! proveBalanceLabel⟩ where
  pc := rfl
  ret := by
    have hs := P.more 0 (e := (0x3FE488#64, 72, (argsD W (retW cd)).flatMap w)) rfl
    have h1 := ProverAsm.Witness.LayoutBuild.usz_ws hs 0 (retW cd) (b := 0x3FE488#64) (by show 0 < 9; decide) (by show (0x3FE488#64 : BitVec 64) = 0x3FE488#64 + BitVec.ofNat 64 (8 * 0); decide) rfl (BitVec.isLt _)
    exact ProverAsm.Runtime.LibcWitness.retOf_word (m := mE d W z ps sp q (retW cd)) (ProverAsm.Bus.X64.wordAt_of_usizeAt h1)
  start := P.vals.start
  kept := P.proc.kept (by show (0x3FE488#64 : BitVec 64) = _; decide)
  call := P.call (by decide)
  data := ⟨rfl, colsA_E W ps sp⟩
  views := views_at P.vals fun _ h ↦ h
  transcript := ⟨P.vals.holds, rfl, rfl, by
    unfold balancePs
    rw [P.argWord 8 (0x3FE490 + 960) (by decide) rfl (by decide), xf_eq]
    rfl, fun b hb ↦ by
    obtain rfl := List.mem_singleton.1 (show b ∈ [(aProof, 248)] from hb)
    exact List.mem_append_left _ (List.mem_append_right _ (by simp [takenB]))⟩
  result := by rw [xf_eq]; rfl
  commitment := commitment_at P.inMem P.vals (P.proc.mapped (by decide +kernel)) rfl fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.2 b hb).1)
  live := ⟨_, by
    have h := live_at (others := takP) (dx := dxC G C W) (a := argsE W ps sp) (M := mE d W z ps sp q (retW cd)) P.vals P.inMem P.inLive rfl ⟨rfl, rfl⟩ (fun _ h ↦ h) ⟨cols_ok.2.1, tak_off P.inMem⟩
    rw [← taken_at (sp := sp) (M := mE d W z ps sp q (retW cd)) (dx := dxC G C W) P.inMem rfl filterD] at h
    exact h, rfl⟩

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **There is such a state**, for each return address. -/
theorem now_exists [End] (ret : Nat) : ∃ σ d W z ps sp q, Now slotOf (startOf cellsAt) σ d W z ps sp q ret := by
  obtain ⟨W, z, ps, sp, q, V⟩ := vals_exist
  obtain ⟨σ, d, h⟩ := heap_exists hostFacts2 (argsD_ok (ret := ret) V)
  exact ⟨σ, d, W, z, ps, sp, q, V, hostFacts2, ProverAsm.Witness.ColdFill.threads2, partsD V, h⟩

/-- **`BusCall` can hold**: with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second worker is there. -/
theorem bus_call_two : ∃ cd S σ pool wp tb cell off sc mx W z ps σ' pool' wp' sc' own a q stack bufs zb st, Placed execCode cd ∧
    BusCall cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx W z ps σ' 2 pool' wp' sc' own a q stack bufs zb st ∧
    PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, P⟩ := now_exists (retW cd)
  exact ⟨cd, _, _, _, _, _, _, _, _, _, W, z, ps, _, _, _, _, _, _, _, _, _, _, _, hc, P.busCall cd, P.proc.now.ready, P.proc.now.second⟩

#guard_axioms bus_call_two

end ProverAsm.Witness.BusCut
