module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.StartWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundLoop
public import ProverAsm.Commit.X64.Keep.Start
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.StartWalks

/-!
# The position tables of `prove_layer`: from directive 8263 to the first round (x86-64)

- `RowIn`: what the start needs of the state at 8263: the last row in a block of the run, the claim's weights, `κ`;
- `LRun.claimGet`: the claim's blocks are as at the entry;
- `start`: the run comes to the first round's head, the tables `tab0` of the weights and the row in a block of their own, or an allocation was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr psSize)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (rbpSlots layerCode)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll learnOk)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks claimBlocks inRange_of_lt eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverAsm.Bus.X64.Sort (ev_add ev_eq)
open Round (RK RV RS GS RAt QHead c8373 tabB stab stab_lt)
open Pair (keepO)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **The state at 8263**, as the start needs it: the scalars `row` at `rp` in a block of the run, the claim's weights `w` at `wp`. -/
structure RowIn [Kraken.Labels] (c : LCall) (x : Rx) (w row : Nat → E) (κ : E) (rp wp : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = c.l + 16#64
  rbp : reg d .rbp = rspOf c.m0 - 8#64
  r12 : reg d .r12 = 1600#64
  df : d.df = false
  saved : Saved (rbpSlots c.m0) c.m0 d.dmem
  run : x.Run c d
  nW : WordAt d.dmem (c.l + 336#64) 8 1600
  wPtr : WordAt d.dmem (c.l + 1088#64) 8 wp.toNat
  rowPtr : WordAt d.dmem (c.l + 480#64) 8 rp.toNat
  psPtr : WordAt d.dmem (c.l + 608#64) 8 c.ps.toNat
  kap : KarAt d.dmem (c.l + 1664#64) (c.l + 1856#64) (c.l + 1680#64) κ ∧ WordAt d.dmem (c.l + 1016#64) 8 (toF κ).c2.toNat
  rowB : (rp, 38400) ∈ x.bl
  rowIs : ElemsAt d.dmem rp 1600 row
  wReg : ∀ q, InRange wp 38400 q → InRegions (claimBlocks c.pb c.wb) q
  wNw : NoWrap wp 38400
  wIs : ElemsAt c.m0.dmem wp 1600 w

/-- The memory of the blocks is as in `d0`. -/
def Same (bl : List Region) (d0 d : DataMem) : Prop := ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → d.get? q = d0.get? q

/-- Entry `j` of the tables. -/
def ent (w row : Nat → E) (j : Nat) : LocalEntry := ⟨w j, row j, row (keccakAlong j 1), row (keccakAlong j 2)⟩

/-- The tables' first `n` entries at `p`, the other blocks as in `d0`. -/
def Tabs (K : List Region) (d0 : DataMem) (w row : Nat → E) (p : BitVec 64) (n : Nat) (d : DataMem) : Prop := Same K d0 d ∧ ∀ j < n, EntryAt d (p + BitVec.ofNat 64 (96 * j)) (ent w row j)

/-- The ghosts of 8263 that later ones keep. -/
def low0 (j : Nat) : Prop := j < 18 ∨ (20 ≤ j ∧ j < 54) ∨ (124 ≤ j ∧ j < 127)

/-- The ghosts at 8263. -/
def g0 [Kraken.Labels] (c : LCall) (κ : E) (wp : BitVec 64) (d : DataMem) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG (blank c) 74472 j else if j = 53 then wp else if 124 ≤ j then limb (toF κ) (j - 124) else word d (c.l + BitVec.ofNat 64 (keepO.getD (j - 20) 0 + 16))

end

public section

section
variable [Kraken.Labels] {c : LCall} {x : Rx} {d : MachineData}

/-- **The claim's blocks are as at the entry**, off the frame and the run's blocks. -/
theorem claimGet (he : LEntry c) (h : x.Run c d) {q : BitVec 64} (hq : InRegions (claimBlocks c.pb c.wb) q) :
    d.dmem.get? q = c.m0.dmem.get? q ∧ (d.dmem.get? q).isSome ∧ ¬scratchRet c.m0 c.N q ∧ ∀ b ∈ x.bl, ¬InRange b.1 b.2 q := by
  obtain ⟨b, hb, hin⟩ := hq
  have hbr : b ∈ c.rs := List.mem_append_right _ hb
  have hr : InRegions c.rs q := ⟨b, hbr, hin⟩
  obtain ⟨h1, -, h3, h4, h5, -⟩ := he.rsOff q hr
  obtain ⟨hnw, hmap⟩ := he.rsOk b hbr
  have hm0 : (c.m0.dmem.get? q).isSome := by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    exact hmap i hi
  have hsh : ¬c.X.Shared c.lines c.m0.dmem q := he.shared q (.inr (.inr (.inr (.inl hr))))
  have hap := he.rsApart
  have hoff : ∀ b' ∈ (c.out, 456) :: scratchBlocks c.tb c.pdb, ¬InRange b'.1 b'.2 q := fun b' hb' hq' ↦ by
    have hnw' := (he.rsOk b' (by
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb'))))).1
    have ha : Apart b'.1 b'.2 b.1 b.2 := by
      have hap' : ((c.out, 456) :: (c.scr, 48) :: (c.ca, 456) :: (scratchBlocks c.tb c.pdb ++ claimBlocks c.pb c.wb)).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := hap
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact (List.pairwise_cons.mp hap').1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
      · exact (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hap').2).2).2).2.2 _ hb' _ hb
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ha hnw' hnw hin hq'
  have hg : d.dmem.get? q = c.m0.dmem.get? q := by
    refine h.frame.get_eq h5 ?_ ?_ hm0
    · rintro (hw | hw | ⟨b', hb', hw⟩ | hw | hw)
      · exact h1 (scratch_ret hw)
      · exact hoff _ (List.mem_cons_self ..) hw
      · exact hoff _ (List.mem_cons_of_mem _ hb') hw
      · exact h3 hw
      · exact hsh (.inl hw)
    · rintro (hw | hw)
      · exact hsh (oldLine_shared hw)
      · exact h4 (block_blocks hw)
  exact ⟨hg, by rw [hg]; exact hm0, h1, fun b' hb' hq' ↦ (h.block_off he hb' hq').2.2 hr⟩

omit [Kraken.Labels] in
theorem Same.dep {bl bl' : List Region} {d0 : DataMem} {fr : List (Nat × Nat)} (hs : ∀ b ∈ bl, b ∈ bl') : Dep c bl' fr (Same bl d0) := fun _ _ h1 _ h b hb q hq ↦ (h1 b (hs b hb) q hq).trans (h b hb q hq)

omit [Kraken.Labels] in
theorem Tabs.dep {K bl' : List Region} {d0 : DataMem} {w row : Nat → LeanVM.Parameters.E} {p : BitVec 64} {n : Nat} {fr : List (Nat × Nat)} (hs : ∀ b ∈ K, b ∈ bl') (hp : (p, 153600) ∈ bl') (hn : n ≤ 1600) :
    Dep c bl' fr (Tabs K d0 w row p n) := fun d d' h1 h2 h ↦ ⟨Same.dep hs d d' h1 h2 h.1, fun j hj ↦ (h.2 j hj).congr fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h1 _ hp _ (inRange_of_lt _ (show 96 * j + i < 153600 by omega))⟩

end

theorem keepO_ok : keepO.length = 33 ∧ (∀ i < 33, keepO.getD i 0 + 24 ≤ 74480) := by decide

theorem keepW_mem {w : Write} (hw : w ∈ Pair.keepW) : ∃ i < 33, w = ⟨0, keepO.getD i 0 + 16, 8, .var (20 + i)⟩ := by
  have h : Pair.keepW = (List.range 33).map fun i ↦ ⟨0, keepO.getD i 0 + 16, 8, .var (20 + i)⟩ := by decide +kernel
  rw [h] at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact ⟨i, List.mem_range.mp hi, rfl⟩

variable [Host] {k S : Nat} {c : LCall} {x : Rx} {w row : Nat → LeanVM.Parameters.E} {κ : LeanVM.Parameters.E} {rp wp : BitVec 64} {s0 st : MachineState} {g : Nat → BitVec 64}

/-- **The place 8263.** -/
theorem enter (he : LEntry c) (h : RowIn c x w row κ rp wp st.data) (hpc : st.pc = Host.addrOf (k + 8263)) :
    Pl k c c8263 x [] (Same x.bl st.data.dmem) (fun g ↦ g = g0 c κ wp st.data.dmem) (g0 c κ wp st.data.dmem) st := by
  have L := h.run.lst he (r := 16) h.rsp h.df
  have hf : Fixed (blank c) 74472 (g0 c κ wp st.data.dmem) := fixed_start (c := c) fun j ↦ if j = 53 then wp else if 124 ≤ j then limb (toF κ) (j - 124) else word st.data.dmem (c.l + BitVec.ofNat 64 (keepO.getD (j - 20) 0 + 16))
  have hb0 : (c8263.envAt k (g0 c κ wp st.data.dmem) st.data).base 0 = c.l := Env.base_eq (reg0 hf (by decide))
  have hmap : ∀ o, o + 8 ≤ 74480 → Mapped st.data.dmem (c.l + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (L.stk _ (he.frameOk.1.frame_stack (o := o + i) (show o + i < 74480 by omega))).1
  refine TAt.mk' he hf (by decide) rfl (by decide) hpc (fun q hq ↦ (L.stk q hq).1)
    ⟨fun r b n hr hb ↦ ?_, fun r _ b _ n _ hr _ _ _ hb _ ↦ ?_⟩ (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ hq ↦ absurd hq List.not_mem_nil)
    (fun _ hq ↦ absurd hq List.not_mem_nil) ⟨⟨h.run, h.df, h.saved, Same.dep fun _ h ↦ h, fun _ _ _ _ ↦ rfl⟩, rfl⟩
  · rw [Cut.regions_get, show c8263.rs[r]? = none from List.getElem?_eq_none hr] at hb
    cases hb
  · rw [Cut.regions_get, show c8263.rs[r]? = none from List.getElem?_eq_none hr] at hb
    cases hb
  · have hp : p ∈ [(Reg64.rsp, Sym.ptr 0 16), (.rbp, .var 7), (.r12, .lit 1600)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine h.rsp.trans ?_
      show _ = (c8263.envAt k (g0 c κ wp st.data.dmem) st.data).base 0 + BitVec.ofInt 64 16
      rw [hb0]; rfl
    · refine h.rbp.trans ?_
      exact (fixed_rbp hf).symm
    · exact h.r12
  · have key : ∀ {o : Nat} {v : BitVec 64}, WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 v.toNat → st.data.dmem.get? ((c8263.envAt k (g0 c κ wp st.data.dmem) st.data).base 0 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) ∨ 8 ≤ i :=
      fun {o v} hv ↦ by
        by_cases hi8 : i < 8
        · refine .inl ?_
          rw [hb0, BitVec.ofNat_add, ← BitVec.add_assoc]
          exact known_of hv hi8
        · exact .inr (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.kap.1
    have hw : w ∈ (⟨0, 336, 8, .lit 1600⟩ :: ⟨0, 1088, 8, .var 53⟩ :: (Pair.kappaW ++ Pair.keepW) : List Write) := hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (key (o := 336) (v := 1600#64) h.nW).resolve_right (Nat.not_le.mpr hi)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (key (o := 1088) (v := wp) h.wPtr).resolve_right (Nat.not_le.mpr hi)
    rcases List.mem_append.mp hw with hw | hw
    · simp only [Pair.kappaW, List.mem_cons, List.not_mem_nil, or_false] at hw
      have off8 : ∀ a b : Nat, c.l + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.l + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (key (o := 1664) (v := (toF κ).c0) h1).resolve_right (Nat.not_le.mpr hi)
      · exact (key (o := 1672) (v := (toF κ).c1) (off8 1664 8 ▸ h2)).resolve_right (Nat.not_le.mpr hi)
      · exact (key (o := 1856) (v := (toF κ).c2) h3).resolve_right (Nat.not_le.mpr hi)
      · exact (key (o := 1864) (v := (toF κ).c0 ^^^ (toF κ).c1) (off8 1856 8 ▸ h4)).resolve_right (Nat.not_le.mpr hi)
      · exact (key (o := 1680) (v := (toF κ).c0 ^^^ (toF κ).c2) h5).resolve_right (Nat.not_le.mpr hi)
      · exact (key (o := 1688) (v := (toF κ).c1 ^^^ (toF κ).c2) (off8 1680 8 ▸ h6)).resolve_right (Nat.not_le.mpr hi)
      · exact (key (o := 1016) (v := (toF κ).c2) h.kap.2).resolve_right (Nat.not_le.mpr hi)
    · obtain ⟨j, hj, rfl⟩ := keepW_mem hw
      have e : g0 c κ wp st.data.dmem (20 + j) = word st.data.dmem (c.l + BitVec.ofNat 64 (keepO.getD j 0 + 16)) := by
        unfold g0
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 20 + j - 20 = j by omega]
      refine (key (o := keepO.getD j 0 + 16) (v := g0 c κ wp st.data.dmem (20 + j)) ?_).resolve_right (Nat.not_le.mpr hi)
      rw [e]
      exact ProverAsm.Commit.X64.Keep.word_wordAt (hmap _ (keepO_ok.2 j hj))

/-- Another fact of a place's memory. -/
theorem Pl.fact {A : Cut2} {fr : List (Nat × Nat)} {F F' : DataMem → Prop} {Q : (Nat → BitVec 64) → Prop} (hA : Pl k c A x fr F Q g st) (hd : Dep c x.bl fr F') (h : F' st.data.dmem) : Pl k c A x fr F' Q g st :=
  hA.facts ⟨⟨hA.p.1.run, hA.p.1.df, hA.p.1.saved, hd, h⟩, hA.p.2⟩

/-- **The loop's ghosts**: the kept ones `gA`, the tables at `p`. -/
@[expose] def QL (gA : Nat → BitVec 64) (p : BitVec 64) (g : Nat → BitVec 64) : Prop := (∀ j, low0 j → g j = gA j) ∧ g 60 = p

/-- … before entry `i`. -/
@[expose] def QI (gA : Nat → BitVec 64) (p : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop := QL gA p g ∧ g 55 = BitVec.ofNat 64 i ∧ g 56 = BitVec.ofNat 64 (24 * i)

/-- **What the loop reads**: the row in the block `rp` of `K`, the claim's weights. -/
structure HypS (c : LCall) (x : Rx) (K : List Region) (d0 : DataMem) (w row : Nat → LeanVM.Parameters.E) (rp wp p : BitVec 64) (gA : Nat → BitVec 64) : Prop where
  bl : x.bl = (p, 153600) :: K
  rowB : (rp, 38400) ∈ K
  rowIs : ElemsAt d0 rp 1600 row
  wReg : ∀ q, InRange wp 38400 q → InRegions (claimBlocks c.pb c.wb) q
  wNw : NoWrap wp 38400
  wIs : ElemsAt c.m0.dmem wp 1600 w
  gw : gA 53 = wp
  gr : gA 23 = rp

section
variable {K : List Region} {d0 : DataMem} {p : BitVec 64} {gA : Nat → BitVec 64} {i : Nat}

/-- **The indices of entry `i`**, in bounds. -/
theorem entry_idx (hp : Placed code k) (he : LEntry c) (hi : i < 1600) (hA : Pl k c c8277 x [] (Tabs K d0 w row p i) (QI gA p i) g st) :
    Goes k s0 (fun st1 ↦ ∃ g1, Pl k c c8317 x [] (Tabs K d0 w row p i) (fun g ↦ QI gA p i g ∧ g 57 = BitVec.ofNat 64 (keccakAlong i 1) ∧ g 58 = BitVec.ofNat 64 (keccakAlong i 2)) g1 st1) st := by
  obtain ⟨⟨h1, h2⟩, h55, h56⟩ := hA.p.2
  have hix := List.all_eq_true.mp idx_8277 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hix
  have vl : ∀ j, j ≠ 57 → j ≠ 58 → gOf σ8317 (c8277.envAt k g st.data) j = g j := fun j a b ↦ gOf_ne fun q hq ↦ by
    simp only [σ8317, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact a
    · exact b
  refine Goes.of (TAt.noPanic hp hA w8277 pan_8277 hi h55 ⟨nofun, nofun, nofun, fun _ st1 hm _ hpc ↦ .done _ ⟨_, Pl.next (B := c8317) he hA hm hpc (lim := [(0, 336, 344)]) (by decide) k8317 ?_⟩, trivial⟩)
  refine ⟨⟨⟨fun j hj ↦ (vl j (by unfold low0 at hj; omega) (by unfold low0 at hj; omega)).trans (h1 j hj), (vl 60 (by decide) (by decide)).trans h2⟩, (vl 55 (by decide) (by decide)).trans h55,
    (vl 56 (by decide) (by decide)).trans h56⟩, ?_, ?_⟩
  · exact clS_sound (env := c8277.envAt k g st.data) (v := 55) h55 hix.1
  · exact clS_sound (env := c8277.envAt k g st.data) (v := 55) h55 hix.2

/-- The elements of entry `i`, in the order of its words. -/
@[expose] def entE (w row : Nat → LeanVM.Parameters.E) (i j : Nat) : LeanVM.Parameters.E := match j with
  | 0 => w i
  | 1 => row i
  | 2 => row (keccakAlong i 1)
  | _ => row (keccakAlong i 2)

omit [Host] in
theorem bits_eq : keccakBits = 1600 := by decide

/-- Where the code reads and writes at entry `i`. -/
@[expose] def AtE (rp wp p : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 70 = wp + BitVec.ofNat 64 (24 * i) ∧ g 71 = rp + BitVec.ofNat 64 (24 * i) ∧ g 72 = rp + BitVec.ofNat 64 (24 * keccakAlong i 1) ∧ g 73 = rp + BitVec.ofNat 64 (24 * keccakAlong i 2) ∧
    g 74 = p + BitVec.ofNat 64 (96 * i)

/-- The scalars of entry `i` in memory. -/
theorem ent_mem (he : LEntry c) (H : HypS c x K d0 w row rp wp p gA) (hi : i < 1600) {d : MachineData} (hR : x.Run c d) (hT : Tabs K d0 w row p i d.dmem) (hg : AtE rp wp p i g) :
    ∀ j < 4, Reg1 c.dc d (g (70 + j), 24) ∧ ElemAt d.dmem (g (70 + j)) (entE w row i j) ∧ ∀ q, InRange (g (70 + j)) 24 q → ¬InRange p 153600 q := by
  obtain ⟨h0, h1, h2, h3, -⟩ := hg
  have hrM : (rp, 38400) ∈ x.bl := by rw [H.bl]; exact List.mem_cons_of_mem _ H.rowB
  have hpM : (p, 153600) ∈ x.bl := by rw [H.bl]; exact List.mem_cons_self ..
  have al : ∀ k, keccakAlong i k < 1600 := fun k ↦ bits_eq ▸ along_lt (bits_eq ▸ hi) k
  have hrow : ∀ a < 1600, Reg1 c.dc d (rp + BitVec.ofNat 64 (24 * a), 24) ∧ ElemAt d.dmem (rp + BitVec.ofNat 64 (24 * a)) (row a) ∧ ∀ q, InRange (rp + BitVec.ofNat 64 (24 * a)) 24 q → ¬InRange p 153600 q := fun a ha ↦ by
    have hb := hR.blk he hrM (o := 24 * a) (n := 24) (by decide) (show 24 * a + 24 ≤ 38400 by omega)
    refine ⟨hb.1, ElemAt.congr (H.rowIs a ha) fun o ho ↦ hT.1 _ H.rowB _ (hb.2 _ (inRange_of_lt _ ho)), fun q hq ↦ hR.apart hrM hpM (fun e ↦ absurd (show (38400 : Nat) = 153600 from congrArg Prod.snd e) (by decide)) (hb.2 q hq)⟩
  have hsub : ∀ q, InRange (wp + BitVec.ofNat 64 (24 * i)) 24 q → InRange wp 38400 q := fun q hq ↦ by
    obtain ⟨o, ho, rfl⟩ := eq_add_of_inRange hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)
  have hw : Reg1 c.dc d (wp + BitVec.ofNat 64 (24 * i), 24) ∧ ElemAt d.dmem (wp + BitVec.ofNat 64 (24 * i)) (w i) ∧ ∀ q, InRange (wp + BitVec.ofNat 64 (24 * i)) 24 q → ¬InRange p 153600 q := by
    have cg := fun q (hq : InRange (wp + BitVec.ofNat 64 (24 * i)) 24 q) ↦ claimGet he hR (H.wReg q (hsub q hq))
    have hnw : wp.toNat + 38400 ≤ 2 ^ 64 := H.wNw
    refine ⟨⟨Nat.succ_pos 23, fun o ho ↦ (cg _ (inRange_of_lt _ ho)).2.1, ?_, fun q hq hf ↦ (cg q hq).2.2.1 (frame_ret he hf)⟩, ElemAt.congr (H.wIs i hi) fun o ho ↦ (cg _ (inRange_of_lt _ ho)).1,
      fun q hq ↦ (cg q hq).2.2.2 _ hpM⟩
    show (wp + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ _
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  intro j hj
  interval_cases j
  · rw [show g (70 + 0) = _ from h0]; exact hw
  · rw [show g (70 + 1) = _ from h1]; exact hrow i hi
  · rw [show g (70 + 2) = _ from h2]; exact hrow _ (al 1)
  · rw [show g (70 + 3) = _ from h3]; exact hrow _ (al 2)

/-- **The scalars of entry `i` have their ghosts.** -/
theorem entry_read (he : LEntry c) (H : HypS c x K d0 w row rp wp p gA) (hi : i < 1600)
    (hA : Pl k c c8317 x [] (Tabs K d0 w row p i) (fun g ↦ QI gA p i g ∧ g 57 = BitVec.ofNat 64 (keccakAlong i 1) ∧ g 58 = BitVec.ofNat 64 (keccakAlong i 2)) g st) :
    ∃ g1, Pl k c c8317W x [] (Tabs K d0 w row p i) (fun g ↦ QI gA p i g ∧ AtE rp wp p i g ∧ ∀ j < 4, inG g j = toF (entE w row i j)) g1 st := by
  obtain ⟨hS, ⟨⟨h1, h2⟩, h55, h56⟩, h57, h58⟩ := hA.p
  let E := c8317.envAt k g st.data
  have g53 : g 53 = wp := (h1 53 (by unfold low0; decide)).trans H.gw
  have g23 : g 23 = rp := (h1 23 (by unfold low0; decide)).trans H.gr
  have vl : ∀ j, (j < 70 ∨ 75 ≤ j) → gOf σR E j = g j := fun j hj ↦ gOf_ne fun q hq ↦ by
    simp only [σR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  have e57 : (Sym.var 57).eval E = BitVec.ofNat 64 (keccakAlong i 1) := h57
  have e58 : (Sym.var 58).eval E = BitVec.ofNat 64 (keccakAlong i 2) := h58
  have e56 : (Sym.var 56).eval E = BitVec.ofNat 64 (24 * i) := h56
  have hat : AtE rp wp p i (gOf σR E) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show g 53 + g 56 = _
      rw [g53, h56]
    · show g 23 + g 56 = _
      rw [g23, h56]
    · refine (ev_add ..).trans (show g 23 + _ = _ from ?_)
      rw [g23, nv_mul (nv_add e57 (nv_mul e57 2)) 8]
      exact congrArg (rp + BitVec.ofNat 64 ·) (by omega)
    · refine (ev_add ..).trans (show g 23 + _ = _ from ?_)
      rw [g23, nv_mul (nv_add e58 (nv_mul e58 2)) 8]
      exact congrArg (rp + BitVec.ofNat 64 ·) (by omega)
    · refine (ev_add ..).trans (show g 60 + _ = _ from ?_)
      rw [h2, nv_mul e56 4]
      exact congrArg (p + BitVec.ofNat 64 ·) (by omega)
  have hm := ent_mem he H hi hS.run hS.fact hat
  have hpM : (p, 153600) ∈ x.bl := by rw [H.bl]; exact List.mem_cons_self ..
  have hnew := hS.run.blk he hpM (o := 96 * i) (n := 96) (by decide) (show 96 * i + 96 ≤ 153600 by omega)
  have hf1 : Fixed (blank c) 74472 (gOf σR E) := hA.fixed.of_low fun j hj ↦ vl j (by omega)
  have hr1 : RegsAt c st.data c8317R (gOf σR E) := by
    refine RegsAt.of (rs := [(70, 24), (71, 24), (72, 24), (73, 24), (74, 96)]) (wr := [(74, 96)]) rfl (by decide) (by decide) (fun e he' ↦ ?_) fun e he' e' hee hne q hq ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl
      · exact (hm 0 (by decide)).1
      · exact (hm 1 (by decide)).1
      · exact (hm 2 (by decide)).1
      · exact (hm 3 (by decide)).1
      · show Reg1 c.dc st.data (gOf σR E 74, 96)
        rw [hat.2.2.2.2]; exact hnew.1
    · rw [List.mem_singleton] at he'
      subst he'
      have hq : InRange (gOf σR E 74) 96 q := hq
      rw [hat.2.2.2.2] at hq
      have hq' := hnew.2 q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hee
      rcases hee with rfl | rfl | rfl | rfl | rfl
      · exact fun h ↦ (hm 0 (by decide)).2.2 q h hq'
      · exact fun h ↦ (hm 1 (by decide)).2.2 q h hq'
      · exact fun h ↦ (hm 2 (by decide)).2.2 q h hq'
      · exact fun h ↦ (hm 3 (by decide)).2.2 q h hq'
      · exact absurd rfl hne
  have hA1 : TAt k c c8317R (fun _ _ ↦ True) (gOf σR E) st :=
    hA.edge (B := c8317R) he hA.m hA.pc kR.1 (hr1.fresh he hf1 (by decide)) (fun q hq ↦ by
      simp only [alS, List.mem_cons, List.not_mem_nil, or_false] at hq
      have z : ∀ a : BitVec 64, a = a + BitVec.ofInt 64 0 := fun a ↦ (BitVec.add_zero a).symm
      have ee : ∀ {e : Sym} {j : Nat}, (∀ E' : Env, (∀ j, (j < 70 ∨ 75 ≤ j) → E'.vars j = g j) → e.eval E' = e.eval E) → gOf σR E j = e.eval E → e.eval (c8317R.envAt k (gOf σR E) st.data) = gOf σR E j :=
        fun h h' ↦ (h _ vl).trans h'.symm
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact (ee (j := 70) (fun E' h ↦ by show BinOp.apply .add .W64 (E'.vars 53) (E'.vars 56) = _; rw [h 53 (by decide), h 56 (by decide)]; rfl) rfl).trans (z _)
      · exact (ee (j := 71) (fun E' h ↦ by show BinOp.apply .add .W64 (E'.vars 23) (E'.vars 56) = _; rw [h 23 (by decide), h 56 (by decide)]; rfl) rfl).trans (z _)
      · exact (ee (j := 72) (fun E' h ↦ by show BinOp.apply .add .W64 (E'.vars 23) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E'.vars 57) (BinOp.apply .mul .W64 (E'.vars 57) 2)) 8) = _; rw [h 23 (by decide), h 57 (by decide)]; rfl) rfl).trans (z _)
      · exact (ee (j := 73) (fun E' h ↦ by show BinOp.apply .add .W64 (E'.vars 23) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E'.vars 58) (BinOp.apply .mul .W64 (E'.vars 58) 2)) 8) = _; rw [h 23 (by decide), h 58 (by decide)]; rfl) rfl).trans (z _)
      · exact (ee (j := 74) (fun E' h ↦ by show BinOp.apply .add .W64 (E'.vars 60) (BinOp.apply .mul .W64 (E'.vars 56) 4) = _; rw [h 60 (by decide), h 56 (by decide)]; rfl) rfl).trans (z _)) (fun q hq ↦ absurd hq List.not_mem_nil) trivial
  obtain ⟨g1, hA2, hg1⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) entW (hA1.facts (P' := fun _ _ ↦ True) trivial) kR.2 fun _ _ ↦ trivial
  have hA2 : TAt k c c8317W (fun _ _ ↦ True) g1 st := hA2
  have l1 : ∀ j, (j < 100 ∨ 112 ≤ j) → g1 j = gOf σR E j := fun j hj ↦ hg1 j fun w hw e ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp ha
    have e : j = 100 + a := e
    omega
  have l0 : ∀ j, (j < 70 ∨ 112 ≤ j) → g1 j = g j := fun j hj ↦ (l1 j (by omega)).trans (vl j (by omega))
  have hat1 : AtE rp wp p i g1 := by
    unfold AtE
    rw [l1 70 (by decide), l1 71 (by decide), l1 72 (by decide), l1 73 (by decide), l1 74 (by decide)]
    exact hat
  refine ⟨g1, hA2.facts ⟨hS, ⟨⟨fun j hj ↦ (l0 j (by unfold low0 at hj; omega)).trans (h1 j hj), (l0 60 (by decide)).trans h2⟩, (l0 55 (by decide)).trans h55, (l0 56 (by decide)).trans h56⟩, hat1, fun j hj ↦ ?_⟩⟩
  have hm1 := (ent_mem he H hi hS.run hS.fact hat1 j hj).2.1
  refine elem_ghost hm1 fun n hn o ho ↦ ?_
  have hk := hA2.m.known _ (of_decide_eq_true (List.all_eq_true.mp ent_known (3 * j + n) (List.mem_range.mpr (by omega)))) o ho
  have hb : (c8317W.envAt k g1 st.data).base (1 + (3 * j + n) / 3) = g1 (70 + j) := by
    rw [show 1 + (3 * j + n) / 3 = 1 + j by omega]
    interval_cases j <;> rfl
  rw [show (c8317W.envAt k g1 st.data).base (1 + (3 * j + n) / 3) = _ from hb] at hk
  rw [show 8 * ((3 * j + n) % 3) + o = 8 * n + o by omega] at hk
  rw [show 100 + 3 * j + n = 100 + (3 * j + n) by omega]
  exact hk

/-- **Entry `i` is written.** -/
theorem entry_write (he : LEntry c) (H : HypS c x K d0 w row rp wp p gA) (hi : i < 1600) {st1 : MachineState}
    (hA : Pl k c c8317W x [] (Tabs K d0 w row p i) (fun g ↦ QI gA p i g ∧ AtE rp wp p i g ∧ ∀ j < 4, inG g j = toF (entE w row i j)) g st)
    (hm : Match (c8317W.envAt k g st.data) w8317.S0 st1.data) : St c x [] (Tabs K d0 w row p (i + 1)) st1.data := by
  obtain ⟨hS, -, hat, hin⟩ := hA.p
  have hpM : (p, 153600) ∈ x.bl := by rw [H.bl]; exact List.mem_cons_self ..
  have hnew := hS.run.blk he hpM (o := 96 * i) (n := 96) (by decide) (show 96 * i + 96 ≤ 153600 by omega)
  have b5 : (c8317W.regions g)[5]? = some (p + BitVec.ofNat 64 (96 * i), 96) := by
    rw [Cut.regions_get]; show some (g 74, 96) = _; rw [hat.2.2.2.2]
  have hlim : ∀ q, InLim (c8317W.envAt k g st.data) l8317 q → InRange c.l 74480 q ∨ InRange (p + BitVec.ofNat 64 (96 * i)) 96 q := fun q ⟨v, hv, b, sz, hb, q1, q2⟩ ↦ by
    have hb : (c8317W.regions g)[v.1]? = some (b, sz) := hb
    simp only [l8317, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · rw [reg0 hA.fixed (by decide)] at hb
      cases hb
      exact .inl (by unfold InRange; bv_omega)
    · rw [b5] at hb
      cases hb
      exact .inr (by unfold InRange; bv_omega)
  obtain ⟨hR, hS1, -, hdf⟩ := hA.leaf he hS.run hm (by decide) (lim := l8317) (by decide) (by decide +kernel) fun q ⟨v, hv, b, sz, hb, q1, q2⟩ ↦ by
    have hb : (c8317W.regions g)[v.1]? = some (b, sz) := hb
    rw [show l8317.filter (·.1 != 0) = [(5, 0, 96)] by decide, List.mem_singleton] at hv
    subst hv
    rw [b5] at hb
    cases hb
    exact .inr ⟨_, hpM, hnew.2 q (show InRange (p + BitVec.ofNat 64 (96 * i)) 96 q by unfold InRange; bv_omega)⟩
  have hS2 := hS1.mono hlim
  have hnk : ∀ b ∈ K, b ≠ (p, 153600) := fun b hb e ↦ by
    have h := hS.run.blApart
    rw [H.bl] at h
    have := (List.pairwise_cons.mp h).1 b hb
    rw [e] at this
    unfold Apart at this
    dsimp only at this
    omega
  have hnw : p.toNat + 153600 ≤ 2 ^ 64 := (hS.run.frame.2.2.1.2.2 _ (hS.run.blocks _ hpM).1).2.1
  refine ⟨hR, hdf.trans hS.df, hS.run.saved he hS.saved hS2 fun q hq ↦ .inr ⟨_, hpM, hnew.2 q hq⟩, Tabs.dep (fun b hb ↦ by rw [H.bl]; exact List.mem_cons_of_mem _ hb) hpM (by omega), fun b hb q hq ↦ ?_, fun j hj ↦ ?_⟩
  · have hbM : b ∈ x.bl := by rw [H.bl]; exact List.mem_cons_of_mem _ hb
    exact (hS2 q fun hf ↦ hf.elim (fun hf ↦ (hS.run.block_off he hbM hq).1 (frame_ret he hf)) fun hf ↦ hS.run.apart hbM hpM (hnk b hb) hq (hnew.2 q hf)).trans (hS.fact.1 b hb q hq)
  · by_cases hlt : j < i
    · refine (hS.fact.2 j hlt).congr fun o ho ↦ hS2 _ fun hf ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hf
      have hin' : InRange p 153600 (p + BitVec.ofNat 64 (96 * j + o)) := inRange_of_lt _ (by omega)
      refine hf.elim (fun hf ↦ (hS.run.block_off he hpM hin').1 (frame_ret he hf)) fun hf ↦ ?_
      unfold InRange at hf
      have e1 : (p + BitVec.ofNat 64 (96 * j + o)).toNat = p.toNat + (96 * j + o) := toNat_add_ofNat _ _ (by omega)
      have e2 : (p + BitVec.ofNat 64 (96 * i)).toNat = p.toNat + 96 * i := toNat_add_ofNat _ _ (by omega)
      rw [BitVec.toNat_sub, e1, e2, Nat.mod_eq_of_lt (by omega)] at hf
      omega
    · obtain rfl : j = i := by omega
      have hel : ∀ a < 4, ElemAt st1.data.dmem (p + BitVec.ofNat 64 (96 * j) + BitVec.ofNat 64 (24 * a)) (entE w row j a) := fun a ha ↦
        Round.elem_words (w := fun n ↦ g (100 + (3 * a + n))) (fun n hn ↦ by
          rw [BitVec.add_assoc (p + _), ← BitVec.ofNat_add, show 24 * a + 8 * n = 8 * (3 * a + n) by omega]
          exact Round.TAt.wrote hm b5 (by omega) (List.all_eq_true.mp wr_8317 (3 * a + n) (List.mem_range.mpr (by omega)))) fun n hn ↦ by
          rw [← hin a ha]
          unfold limb inG
          interval_cases n
          · exact congrArg g (by omega)
          · exact congrArg g (by omega)
          · exact congrArg g (by omega)
      have h0 := hel 0 (by decide)
      rw [show p + BitVec.ofNat 64 (96 * j) + BitVec.ofNat 64 (24 * 0) = p + BitVec.ofNat 64 (96 * j) from BitVec.add_zero _] at h0
      exact ⟨h0, hel 1 (by decide), hel 2 (by decide), hel 3 (by decide)⟩

/-- **One entry.** -/
theorem entry_step (hp : Placed code k) (he : LEntry c) (H : HypS c x K d0 w row rp wp p gA) (hi : i < 1600) (hA : Pl k c c8277 x [] (Tabs K d0 w row p i) (QI gA p i) g st) :
    Goes k s0 (fun st1 ↦ ∃ g1, (i + 1 < 1600 ∧ Pl k c c8277 x [] (Tabs K d0 w row p (i + 1)) (QI gA p (i + 1)) g1 st1) ∨
      (i + 1 = 1600 ∧ Pl k c c8349 x [] (Tabs K d0 w row p (i + 1)) (QL gA p) g1 st1)) st := by
  refine (entry_idx hp he hi hA).bind fun st ⟨g, hA⟩ ↦ ?_
  obtain ⟨g, hA⟩ := entry_read he H hi hA
  obtain ⟨-, ⟨⟨h1, h2⟩, h55, h56⟩, -, -⟩ := hA.p
  have e55 : (Sym.var 55).eval (c8317W.envAt k g st.data) = BitVec.ofNat 64 i := h55
  have e56 : (Sym.var 56).eval (c8317W.envAt k g st.data) = BitVec.ofNat 64 (24 * i) := h56
  have hc := nv_not (nv_eq (nv_add e55 (nv_lit 1)) (nv_lit 1600) (by omega) (by decide))
  refine Goes.of (hA.walk hp w8317 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcs, hpc⟩ ↦ .done _ ⟨_, .inl ⟨?_, hA.edge (B := c8277) he hm hpc kL (fresh2_none (Nat.le_refl _))
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨entry_write he H hi hA hm, ?_⟩⟩⟩, fun st1 ⟨hm, hcs, hpc⟩ ↦ .done _ ⟨_, .inr ⟨?_, hA.edge (B := c8349) he hm hpc k8349 (fresh2_none (Nat.le_refl _))
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨entry_write he H hi hA hm, h1, h2⟩⟩⟩, trivial⟩)
  · have := of_decide_eq_true (hc.symm.trans hcs.1); omega
  · have vl : ∀ j, j ≠ 55 → j ≠ 56 → gOf σL (c8317W.envAt k g st.data) j = g j := fun j a b ↦ gOf_ne fun q hq ↦ by
      simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact a
      · exact b
    exact ⟨⟨fun j hj ↦ (vl j (by unfold low0 at hj; omega) (by unfold low0 at hj; omega)).trans (h1 j hj), (vl 60 (by decide) (by decide)).trans h2⟩, nv_add e55 (nv_lit 1),
      (nv_add (nv_lit 24) e56).trans (congrArg _ (by omega))⟩
  · have := of_decide_eq_false (hc.symm.trans hcs.1); omega

/-- **All entries.** -/
theorem entries (hp : Placed code k) (he : LEntry c) (H : HypS c x K d0 w row rp wp p gA) : ∀ n {i : Nat} {g : Nat → BitVec 64} {st : MachineState}, 1600 = i + 1 + n →
    Pl k c c8277 x [] (Tabs K d0 w row p i) (QI gA p i) g st → Goes k s0 (fun st1 ↦ ∃ g1, Pl k c c8349 x [] (Tabs K d0 w row p 1600) (QL gA p) g1 st1) st
  | 0, i, g, st, hn, hA => (entry_step hp he H (by omega) hA).mono fun st' ⟨g', h⟩ ↦ h.elim (fun h ↦ absurd h.1 (by omega)) fun h ↦ ⟨g', h.1 ▸ h.2⟩
  | n + 1, i, g, st, hn, hA => (entry_step hp he H (by omega) hA).bind fun st' ⟨g', h⟩ ↦ h.elim (fun h ↦ entries hp he H n (i := i + 1) (by omega) h.2) fun h ↦ absurd h.1 (by omega)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start.enter
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start.claimGet
