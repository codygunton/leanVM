module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Frees
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Scan
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.DecideFast

/-!
# `execute_once` (x86-64): the links' table dropped on the `Execution`'s path (2922 to 2974)

The function gives back each full bucket's `Vec<u32>`, then the table. It finds the buckets with hashbrown's iterator, as
`drop_glue::<Mem>` does (`MemDrop.Links`: `It`, `lview`, `tblk`).

- `LkH`: the links' table in the ghosts 228 (control bytes), 229 (mask) and 230 (items), and in the memory `d1`;
- `lvRest v`: the blocks of the `Vec`s from the `v`th full bucket on;
- `Scn`: the iterator's ghosts at the head (2940); `Grp`: at a group (2944); `Bkt`: at a bucket (2956) and past it (2961);
- `end_links`: from 2922 to 2974, the blocks given back.

A window into the table is a block of the heap, so its region is born (`born12`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt)
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits CtrlAt notGrpS mergeGrpS notGrp_low16 mergeGrp_low16 iter_ctz
  ctz32_apply)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview lb tblk It lit_add sub_sub_ofNat ctzShl shl5 xor_cond and16_cond
  sub1_eq0 sub1_toNat cmp_eq_nat align16 take_flatMap_prefix)
open ProverAsm.Runtime.HashTable (RawTable)

@[expose] public section

/-- A cut whose window, region 12, is a block of the heap. -/
abbrev born12 (B : Cut2) : Cut2 := { B with born := [12] }

/-- **The links' table**, `lvh` its buckets' `Vec`s: the ghosts, and what the drop reads of it in `d1`. -/
structure LkH (hm : MemHdrs) (lvh : Nat → VecHdr) (g0 : Nat → BitVec 64) (d1 : DataMem) : Prop where
  g228 : g0 228 = hm.ctrl
  g229 : g0 229 = BitVec.ofNat 64 hm.t.mask
  g230 : g0 230 = BitVec.ofNat 64 (lview hm.t).fullList.length
  maskLt : hm.t.mask < 2 ^ 64
  lenLt : (lview hm.t).fullList.length < 2 ^ 64
  align : hm.ctrl.toNat % 16 = 0
  bytes : hm.t.mask ≠ 0 → ∀ j < hm.t.mask + 16, d1.get? (hm.ctrl + BitVec.ofNat 64 j) = some (hm.t.ctrl j)
  shape : (lview hm.t).Shape
  empty : hm.t.mask = 0 → (lview hm.t).fullList = []
  lv : hm.lv = (lview hm.t).fullList.flatMap (lb lvh)
  vec : hm.t.mask ≠ 0 → ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 →
    VecHdrAt d1 (linkBucket hm.ctrl i + 8#64) (lvh i) (hm.t.val i).length

/-- The blocks of the `Vec`s from the `v`th full bucket on. -/
def lvRest (hm : MemHdrs) (lvh : Nat → VecHdr) (v : Nat) : List Region :=
  ((lview hm.t).fullList.drop v).flatMap (lb lvh)

/-- **The iterator's ghosts at the head**: group `G` from bit `j0`, `v` full buckets done. -/
structure Scn (hm : MemHdrs) (G j0 v : Nat) (g : Nat → BitVec 64) : Prop where
  it : It (lview hm.t) G j0 v
  g233 : g 233 = BitVec.ofNat 64 ((lview hm.t).fullList.length - v)
  g234 : g 234 = hm.ctrl - BitVec.ofNat 64 (512 * G)
  g235 : g 235 = hm.ctrl + BitVec.ofNat 64 (16 * (G + 1))
  g236 : (g 236).toNat % 2 ^ 16 = fullBits (lview hm.t) G >>> j0 <<< j0

/-- **The ghosts at group `G + 1`**, not read yet. -/
structure Grp (hm : MemHdrs) (G v : Nat) (g : Nat → BitVec 64) : Prop where
  it : It (lview hm.t) (G + 1) 0 v
  whole : 16 * (G + 1) + 16 ≤ hm.t.mask + 1
  g233 : g 233 = BitVec.ofNat 64 ((lview hm.t).fullList.length - v)
  g234 : g 234 = hm.ctrl - BitVec.ofNat 64 (512 * G)
  g235 : g 235 = hm.ctrl + BitVec.ofNat 64 (16 * (G + 1))

/-- **The ghosts at the `v`th full bucket**, bit `j` of group `G`. -/
structure Bkt (hm : MemHdrs) (G j v : Nat) (g : Nat → BitVec 64) : Prop where
  it : v + 1 < (lview hm.t).fullList.length → It (lview hm.t) G (j + 1) (v + 1)
  more : v < (lview hm.t).fullList.length
  j16 : j < 16
  nth : (lview hm.t).fullList[v]? = some (16 * G + j)
  le : 16 * G + j ≤ hm.t.mask
  full : (hm.t.ctrl (16 * G + j)).toNat < 0x80
  g233 : g 233 = BitVec.ofNat 64 ((lview hm.t).fullList.length - v)
  g234 : g 234 = hm.ctrl - BitVec.ofNat 64 (512 * G)
  g235 : g 235 = hm.ctrl + BitVec.ofNat 64 (16 * (G + 1))
  g236 : (BinOp.apply .and .W32 (g 236) (BinOp.apply .sub .W32 (g 236) (BitVec.ofNat 64 1))).toNat % 2 ^ 16 =
    fullBits (lview hm.t) G >>> (j + 1) <<< (j + 1)

/-- A bucket's end, from the group's buckets' end `e` and its mask `x`. -/
def lkEnd (e x : Sym) : Sym := .bin .sub .W64 e (.bin .shl .W32 (.un .ctz .W32 x) (.lit 5))

/-- The window's base, 32 bytes below a bucket's end. -/
def bktBase (e : Sym) : Sym := .bin .add .W64 e (.lit 18446744073709551584)

/-- The next group's buckets' end and control bytes. -/
def nxt234 : Sym := .bin .add .W64 (.lit 18446744073709551104) (.var 234)
def nxt235 : Sym := .bin .add .W64 (.lit 16) (.var 235)

/-- The edges' new ghosts. -/
def σ2930 : List (Nat × Sym) :=
  [(233, .var 230), (234, .var 228), (235, .bin .add .W64 (.var 228) (.lit 16)), (236, notGrpS 12)]
def σ2940 : List (Nat × Sym) :=
  [(237, lkEnd (.var 234) (.var 236)), (238, bktBase (lkEnd (.var 234) (.var 236)))]
def σ2944 : List (Nat × Sym) := [(234, nxt234), (235, nxt235)]
def σ2944b : List (Nat × Sym) :=
  [(234, nxt234), (235, nxt235), (236, mergeGrpS 12), (237, lkEnd nxt234 (mergeGrpS 12)),
    (238, bktBase (lkEnd nxt234 (mergeGrpS 12)))]
def σLkNext : List (Nat × Sym) :=
  [(233, .bin .sub .W64 (.var 233) (.lit 1)), (236, .bin .and .W32 (.var 236) (.bin .sub .W32 (.var 236) (.lit 1)))]

end

public section

/-! ## The edges -/

theorem lk_edges1 :
    edgeOk2 [] c2922 c2974 12 wv2922.S0 limE = true ∧ edgeOk2 [] c2922 c2962 12 wv2922.S1 limE = true ∧
    edgeOk2 [] c2922 (born12 c2930) 12 wv2922.S2 limE = true ∧
    edgeOk2 σ2930 (born12 c2930) c2940 12 wv2930.S0 limE = true ∧
    edgeOk2 σ2940 c2940 (born12 c2956) 12 wv2940.S0 limE = true ∧
    edgeOk2 [] c2940 (born12 c2944) 12 wv2940.S1 limE = true := by
  decide +kernel

theorem lk_edges2 :
    edgeOk2 σ2944 (born12 c2944) (born12 c2944) 12 wv2944.S0 limE = true ∧
    edgeOk2 σ2944b (born12 c2944) (born12 c2956) 12 wv2944.S1 limE = true := by
  decide +kernel

theorem lk_edges3 :
    edgeOk2 [] (born12 c2956) c2962 12 wv2956.S0 limE = true ∧
    edgeOk2 σLkNext (born12 c2956) c2940 12 wv2956.S0 limE = true ∧
    callOk2 [] [] [] (born12 c2956) c2961 12 wv2956.S1 limE [] [] = true ∧
    edgeOk2 [] c2961 c2962 12 wv2961.S0 limE = true ∧ edgeOk2 σLkNext c2961 c2940 12 wv2961.S0 limE = true := by
  decide +kernel

/-- The leaves write a return address at most. -/
theorem lk_writes :
    writesWithin wv2922.S0 [] = true ∧ writesWithin wv2922.S1 [] = true ∧ writesWithin wv2922.S2 [] = true ∧
    writesWithin wv2930.S0 [] = true ∧ writesWithin wv2940.S0 [] = true ∧ writesWithin wv2940.S1 [] = true ∧
    writesWithin wv2944.S0 [] = true ∧ writesWithin wv2944.S1 [] = true ∧ writesWithin wv2956.S0 [] = true ∧
    writesWithin wv2956.S1 [(0, 0, 8)] = true ∧ writesWithin wv2961.S0 [] = true ∧
    writesWithin wv2962.S1 [(0, 0, 8)] = true := by
  decide +kernel

/-! ## The table's block -/

section
variable {ctrl : BitVec 64} {mask : Nat}

/-- Where the control bytes lie in the table's block. -/
theorem tblk_num (hnw : NoWrap (tblk ctrl mask).1 (tblk ctrl mask).2) :
    (tblk ctrl mask).1.toNat + 32 * (mask + 1) = ctrl.toNat ∧ ctrl.toNat + (mask + 1) + 16 ≤ 2 ^ 64 := by
  unfold NoWrap at hnw
  simp only [tblk] at hnw ⊢
  have hc := ctrl.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnw ⊢
  omega

/-- A byte of the table's block. -/
theorem tblk_in (hnw : NoWrap (tblk ctrl mask).1 (tblk ctrl mask).2) {a : BitVec 64}
    (h1 : ctrl.toNat ≤ a.toNat + 32 * (mask + 1)) (h2 : a.toNat < ctrl.toNat + (mask + 1) + 16) :
    InRange (tblk ctrl mask).1 (tblk ctrl mask).2 a := by
  obtain ⟨e, -⟩ := tblk_num hnw
  rw [inRange_iff hnw, show (tblk ctrl mask).2 = 33 * (mask + 1) + 16 from rfl]
  omega

/-- Group `G`'s control bytes. -/
theorem grp_num (hnw : NoWrap (tblk ctrl mask).1 (tblk ctrl mask).2) {G : Nat} (hG : 16 * G ≤ mask + 1) :
    (ctrl + BitVec.ofNat 64 (16 * G)).toNat = ctrl.toNat + 16 * G ∧
      NoWrap (ctrl + BitVec.ofNat 64 (16 * G)) 16 ∧
      ∀ i < 16, InRange (tblk ctrl mask).1 (tblk ctrl mask).2 (ctrl + BitVec.ofNat 64 (16 * G) + BitVec.ofNat 64 i) := by
  obtain ⟨-, h⟩ := tblk_num hnw
  have e : (ctrl + BitVec.ofNat 64 (16 * G)).toNat = ctrl.toNat + 16 * G := toNat_add_ofNat _ _ (by omega)
  refine ⟨e, by unfold NoWrap; omega, fun i hi ↦ tblk_in hnw ?_ ?_⟩ <;>
    rw [toNat_add_ofNat _ _ (by omega), e] <;> omega

/-- Bucket `i`. -/
theorem bkt_num (hnw : NoWrap (tblk ctrl mask).1 (tblk ctrl mask).2) {i : Nat} (hi : i ≤ mask) :
    (linkBucket ctrl i).toNat = ctrl.toNat - 32 * (i + 1) ∧ 32 * (i + 1) ≤ ctrl.toNat ∧ NoWrap (linkBucket ctrl i) 32 ∧
      ∀ j < 32, InRange (tblk ctrl mask).1 (tblk ctrl mask).2 (linkBucket ctrl i + BitVec.ofNat 64 j) := by
  obtain ⟨h0, h⟩ := tblk_num hnw
  have hle : 32 * (i + 1) ≤ ctrl.toNat := by omega
  have hc := ctrl.isLt
  have e : (linkBucket ctrl i).toNat = ctrl.toNat - 32 * (i + 1) := by
    unfold linkBucket
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨e, hle, by unfold NoWrap; omega, fun j hj ↦ tblk_in hnw ?_ ?_⟩ <;>
    rw [toNat_add_ofNat _ _ (by omega), e] <;> omega

end

/-! ## The links' blocks -/

section
variable {hm : MemHdrs} {lvh : Nat → VecHdr} {g0 : Nat → BitVec 64} {d1 : DataMem}

theorem LkH.rest0 (h : LkH hm lvh g0 d1) : lvRest hm lvh 0 = hm.lv := by rw [h.lv]; rfl

/-- The `v`th full bucket's `Vec` first. -/
theorem lvRest_cons {v i : Nat} (h : (lview hm.t).fullList[v]? = some i) :
    lvRest hm lvh v = lb lvh i ++ lvRest hm lvh (v + 1) := by
  obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold lvRest
  rw [List.drop_eq_getElem_cons hv, List.flatMap_cons]

theorem lvRest_end {v : Nat} (h : (lview hm.t).fullList.length ≤ v) : lvRest hm lvh v = [] := by
  unfold lvRest
  rw [List.drop_eq_nil_of_le h]
  rfl

end

/-- No range, no byte. -/
theorem no_lim {E : Env} {a : BitVec 64} (h : InLim E [] a) : False := by
  obtain ⟨q, hq, -⟩ := h
  cases hq

/-- **A bucket's end and base**: from the group's buckets' end and the first bit `j` of the mask. -/
theorem bkt_eval [Kraken.Labels] {E : Env} {e x : Sym} {ctrl : BitVec 64} {mask G j : Nat}
    (hnw : NoWrap (tblk ctrl mask).1 (tblk ctrl mask).2) (hj : j < 16) (hi : 16 * G + j ≤ mask)
    (he : e.eval E = ctrl - BitVec.ofNat 64 (512 * G)) (hx : ((x.eval E).setWidth 32).ctz.toNat = j) :
    (lkEnd e x).eval E = linkBucket ctrl (16 * G + j) + BitVec.ofNat 64 32 ∧
      (bktBase (lkEnd e x)).eval E = linkBucket ctrl (16 * G + j) := by
  obtain ⟨hb, hle, -⟩ := bkt_num hnw hi
  have hc := ctrl.isLt
  have h1 : (lkEnd e x).eval E = linkBucket ctrl (16 * G + j) + BitVec.ofNat 64 32 := by
    show BinOp.apply .sub .W64 (e.eval E) (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (x.eval E)) (BitVec.ofNat 64 5)) = _
    rw [ctz32_apply, hx, ctzShl j hj, he]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold linkBucket
    rw [sub_sub_ofNat, show 32 * (16 * G + j + 1) = 512 * G + 32 * j + 32 by ring, BitVec.ofNat_add _ 32, ← BitVec.sub_sub,
      BitVec.sub_add_cancel]
  refine ⟨h1, ?_⟩
  show BinOp.apply .add .W64 ((lkEnd e x).eval E) (BitVec.ofNat 64 18446744073709551584) = _
  rw [h1]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact BitVec.add_zero _

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {rest : List Region} {g0 g : Nat → BitVec 64}
  {d1 : MachineData} {hm : MemHdrs} {lvh : Nat → VecHdr} {st : MachineState} {G j0 v : Nat}

/-- **The facts of the scan**, `v` full buckets' `Vec`s given back. -/
abbrev PLk [Kraken.Labels] (c : Call) (X R : BitVec 64 → Prop) (Lr : Others) (g0 : Nat → BitVec 64) (d1 : MachineData)
    (hm : MemHdrs) (lvh : Nat → VecHdr) (rest : List Region) (v : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PX c X R Lr g0 d1 (lvRest hm lvh v ++ ([tblk hm.ctrl hm.t.mask] ++ rest))

omit [Host] in
theorem tb_mem : tblk hm.ctrl hm.t.mask ∈ lvRest hm lvh v ++ ([tblk hm.ctrl hm.t.mask] ++ rest) :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))

omit [Host] in
/-- The table's block does not wrap, and is not at address zero. -/
theorem PLk.tb [Kraken.Labels] {d : MachineData} (h : PLk c X R Lr g0 d1 hm lvh rest v g d) :
    NoWrap (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 ∧ (tblk hm.ctrl hm.t.mask).1 ≠ 0 := by
  obtain ⟨σ', hrt⟩ := h.rt
  obtain ⟨-, h2, h3, -⟩ := hrt.at'.2.1.2.2 _ ((hrt.live _).mpr (.inl tb_mem))
  exact ⟨h2, h3⟩

omit [Host] in
/-- The table's bytes are as in `d1`. -/
theorem PLk.get [Kraken.Labels] {d : MachineData} (h : PLk c X R Lr g0 d1 hm lvh rest v g d) {a : BitVec 64}
    (ha : InRange (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 a) : d.dmem.get? a = d1.dmem.get? a :=
  h.same a (.inr ⟨_, tb_mem, ha⟩)

omit [Host] in
/-- A group's control bytes. -/
theorem PLk.ctrl [Kraken.Labels] (hL : LkH hm lvh g0 d1.dmem) {d : MachineData}
    (h : PLk c X R Lr g0 d1 hm lvh rest v g d) (h0 : hm.t.mask ≠ 0) (hG : 16 * G ≤ hm.t.mask) {j : Nat} (hj : j < 16) :
    d.dmem.get? (hm.ctrl + BitVec.ofNat 64 (16 * G) + BitVec.ofNat 64 j) = some ((lview hm.t).ctrl (16 * G + j)) := by
  rw [h.get ((grp_num h.tb.1 (by omega)).2.2 j hj), addr_add]
  exact hL.bytes h0 _ (by omega)

/-! ## The scan's steps -/

omit [Host] in
/-- The cuts of the scan. -/
theorem cutX_lk : CutX (born12 c2930) [(228, 16)] ∧ CutX c2940 [] ∧ CutX (born12 c2944) [(235, 16)] ∧
    CutX (born12 c2956) [(238, 32)] ∧ CutX c2961 [] ∧ CutX c2962 [] ∧ CutX c2922 [] ∧ CutX c2974 [] :=
  ⟨⟨rfl, rfl, by decide, rfl, fun _ hq ↦ List.mem_append_left _ hq⟩, ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩, ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ List.mem_append_left _ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩, ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩, ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩,
    ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩, ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩⟩

/-- **A window's freshness** in the scan. -/
theorem fresh_lk (he : Entry c) (hl : EoLabs c) {A B : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} (hA : AtX k c X A P g st)
    {w n : Nat} (hrsB : B.rs = rs2 ++ [(w, n)]) (hborn : B.born = [12]) (hg : ∀ j < 233, g' j = g j) (hn : 0 < n)
    (hnw : NoWrap (g' w) n)
    (hin : ∀ i < n, InRange (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 (g' w + BitVec.ofNat 64 i))
    {d : MachineData} (σ' : RtState) (hrt : RtX c X Lr σ' (lvRest hm lvh v ++ ([tblk hm.ctrl hm.t.mask] ++ rest)) d) :
    Fresh2 c.m0 d (fun a ↦ c.fr.Out a ∨ X a) B g' 12 :=
  fresh_X he hl hT hA hrsB hborn hg hn hrt tb_mem hnw hin

/-- At a bucket (2956). -/
def AtBkt (k : Nat) (c : Call) (X R : BitVec 64 → Prop) (Lr : Others) (g0 : Nat → BitVec 64) (d1 : MachineData)
    (hm : MemHdrs) (lvh : Nat → VecHdr) (rest : List Region) (v : Nat) (st : MachineState) : Prop :=
  ∃ g G j, Bkt hm G j v g ∧ g 238 = linkBucket hm.ctrl (16 * G + j) ∧
    AtX k c X (born12 c2956) (PLk c X R Lr g0 d1 hm lvh rest v) g st

/-- **A bucket reached** by a leaf that ends at the first bit of a group's mask `x`. -/
theorem to_bkt (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) {A : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA)
    {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (233 ≤ q.1)) = true) {S : SState} {st' : MachineState}
    (hA : AtX k c X A (PLk c X R Lr g0 d1 hm lvh rest v) g st) (hm' : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (born12 c2956).i)) (hok : edgeOk2 σ A (born12 c2956) 12 S limE = true)
    (hW : writesWithin S [] = true) {e x : Sym} (h237 : sv σ 237 = lkEnd e x) (h238 : sv σ 238 = bktBase (lkEnd e x))
    (he' : e.eval (A.envAt k g st.data) = hm.ctrl - BitVec.ofNat 64 (512 * G))
    (hx : (x.eval (A.envAt k g st.data)).toNat % 2 ^ 16 = fullBits (lview hm.t) G >>> j0 <<< j0)
    (h0 : (x.eval (A.envAt k g st.data)).toNat % 2 ^ 16 ≠ 0) (it : It (lview hm.t) G j0 v)
    (h233 : gOf σ (A.envAt k g st.data) 233 = BitVec.ofNat 64 ((lview hm.t).fullList.length - v))
    (h234 : gOf σ (A.envAt k g st.data) 234 = hm.ctrl - BitVec.ofNat 64 (512 * G))
    (h235 : gOf σ (A.envAt k g st.data) 235 = hm.ctrl + BitVec.ofNat 64 (16 * (G + 1)))
    (h236 : gOf σ (A.envAt k g st.data) 236 = x.eval (A.envAt k g st.data)) :
    AtBkt k c X R Lr g0 d1 hm lvh rest v st' := by
  obtain ⟨hjb, hb16, hbit, hfirst, hblsr⟩ := iter_ctz hx h0
  generalize hbdef : ((x.eval (A.envAt k g st.data)).setWidth 32).ctz.toNat = b at hjb hb16 hbit hfirst hblsr
  obtain ⟨hnth, hil, hif⟩ := it.cur hjb hb16 hbit hfirst
  have hP : PLk c X R Lr g0 d1 hm lvh rest v g st.data := hA.p
  have hnw := hP.tb.1
  obtain ⟨v37, v38⟩ := bkt_eval hnw hb16 hil he' hbdef
  obtain ⟨-, -, b3, b4⟩ := bkt_num hnw hil
  have g37 : gOf σ (A.envAt k g st.data) 237 = linkBucket hm.ctrl (16 * G + b) + BitVec.ofNat 64 32 := by
    unfold gOf; rw [h237]; exact v37
  have g38 : gOf σ (A.envAt k g st.data) 238 = linkBucket hm.ctrl (16 * G + b) := by
    unfold gOf; rw [h238]; exact v38
  refine ⟨_, G, b, ⟨fun hmore ↦ it.after hjb hb16 hfirst hnth hmore, it.more, hb16, hnth, hil, hif, h233, h234, h235,
    by rw [h236]; exact hblsr⟩, g38, edge_X he hX hT cutX_lk.2.2.2.1 hσ hA hm' hpc hok hW
      (fun a h ↦ (no_lim h).elim) (fresh_lk (hm := hm) (lvh := lvh) (v := v) (rest := rest) he hl hT hA (w := 238) (n := 32)
        rfl rfl (fun j hj ↦ new_ghosts hσ _ hj) (by decide) (by rw [g38]; exact b3) (by rw [g38]; exact b4))
      (fun q hq ↦ ?_) fun q hq ↦ .inl hq⟩
  obtain rfl := List.mem_singleton.mp hq
  show gOf σ (A.envAt k g st.data) 237 = _
  rw [Env.base_eq (show ((born12 c2956).envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[12]? =
    some (gOf σ (A.envAt k g st.data) 238, 32) from rfl), g37, g38]
  rfl

/-- **Past groups without a full bucket** (2944), to the next one's first. -/
theorem groups_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hL : LkH hm lvh g0 d1.dmem) :
    ∀ fuel G g st, hm.t.mask + 1 - 16 * (G + 1) ≤ fuel → Grp hm G v g →
      AtX k c X (born12 c2944) (PLk c X R Lr g0 d1 hm lvh rest v) g st →
      Eventually (step1 Host.exe) (AtBkt k c X R Lr g0 d1 hm lvh rest v) st := by
  intro fuel
  induction fuel with
  | zero =>
    intro G g st hf hG _
    have := hG.whole
    omega
  | succ fuel ih =>
  intro G g st hf hG hA
  have hP : PLk c X R Lr g0 d1 hm lvh rest v g st.data := hA.p
  have hwh := hG.whole
  obtain ⟨o1, o2⟩ := lk_edges2
  obtain ⟨-, -, -, -, -, -, w1, w2, -⟩ := lk_writes
  have hb12 : ((born12 c2944).envAt k g st.data).base 12 = g 235 := Env.base_eq (n := 16) rfl
  have hctrl : CtrlAt ((born12 c2944).envAt k g st.data) 12 (lview hm.t) (16 * (G + 1)) := fun j hj ↦ by
    rw [hb12, hG.g235]
    exact hP.ctrl hL (by omega) (by omega) hj
  have hlow : ((mergeGrpS 12).eval ((born12 c2944).envAt k g st.data)).toNat % 2 ^ 16 = fullBits (lview hm.t) (G + 1) :=
    mergeGrp_low16 hL.shape (show 16 * (G + 1) ≤ hm.t.mask by omega) hctrl
  have hc : (SBool.cmp .eq .W16 (.bin .xor .W16 (movmskB 16 [.load 12 0 8, .load 12 8 8]) (.lit 18446744073709551615))
      (.lit 0)).eval ((born12 c2944).envAt k g st.data) = decide (fullBits (lview hm.t) (G + 1) = 0) := by
    show CmpOp.apply .eq .W16 (BinOp.apply .xor .W16 ((movmskB 16 [.load 12 0 8, .load 12 8 8]).eval
      ((born12 c2944).envAt k g st.data)) (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 0) = _
    rw [xor_cond]
    exact congrArg (fun z ↦ decide (z = 0)) hlow
  have e34 : nxt234.eval ((born12 c2944).envAt k g st.data) = hm.ctrl - BitVec.ofNat 64 (512 * (G + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551104) (g 234) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (18446744073709551104 : Nat) = 2 ^ 64 - 512 by norm_num, lit_add (by decide) (by decide), hG.g234,
      sub_sub_ofNat, show 512 * G + 512 = 512 * (G + 1) by ring]
  have e35 : nxt235.eval ((born12 c2944).envAt k g st.data) = hm.ctrl + BitVec.ofNat 64 (16 * (G + 1 + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 235) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hG.g235, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (G + 1) + 16 = 16 * (G + 1 + 1) by ring]
  refine At2.walk hp hA wv2944 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
    trivial⟩
  · have hz : fullBits (lview hm.t) (G + 1) = 0 := of_decide_eq_true (hc.symm.trans hc'.1)
    obtain ⟨hwh', it'⟩ := hG.it.next hL.shape (by rw [hz]; rfl)
    have hwh' : 16 * (G + 1 + 1) + 16 ≤ hm.t.mask + 1 := hwh'
    have g35 : gOf σ2944 ((born12 c2944).envAt k g st.data) 235 = hm.ctrl + BitVec.ofNat 64 (16 * (G + 1 + 1)) := e35
    obtain ⟨n1, n2, n3⟩ := grp_num hP.tb.1 (G := G + 1 + 1) (by omega)
    have hB := edge_X he hX cutX_lk.2.2.1 cutX_lk.2.2.1 (σ := σ2944) (by decide) hA hm' hpc o1 w1
      (fun a h ↦ (no_lim h).elim) (fresh_lk (hm := hm) (lvh := lvh) (v := v) (rest := rest) he hl cutX_lk.2.2.1 hA
        (w := 235) (n := 16) rfl rfl (fun j hj ↦ new_ghosts (by decide) _ hj) (by decide) (by rw [g35]; exact n2)
        (by rw [g35]; exact n3))
      (fun q hq ↦ by
        obtain rfl := List.mem_singleton.mp hq
        rw [Env.base_eq (show ((born12 c2944).envAt k (gOf σ2944 ((born12 c2944).envAt k g st.data)) st'.data).regions[12]? =
          some (gOf σ2944 ((born12 c2944).envAt k g st.data) 235, 16) from rfl)]
        exact (BitVec.add_zero _).symm)
      (fun q hq ↦ by
        rcases List.mem_append.mp hq with hq | hq
        · exact .inl hq
        · obtain rfl := List.mem_singleton.mp hq
          refine .inr (align16 ?_)
          rw [Env.base_eq (show ((born12 c2944).envAt k (gOf σ2944 ((born12 c2944).envAt k g st.data)) st'.data).regions[12]? =
            some (gOf σ2944 ((born12 c2944).envAt k g st.data) 235, 16) from rfl), g35, n1]
          have := hL.align
          omega)
    exact ih (G + 1) (gOf σ2944 ((born12 c2944).envAt k g st.data)) st' (by omega) ⟨it', hwh', hG.g233, e34, g35⟩ hB
  · have hz : fullBits (lview hm.t) (G + 1) ≠ 0 := of_decide_eq_false (hc.symm.trans hc'.1)
    exact .done _ (to_bkt he hl hX cutX_lk.2.2.1 (σ := σ2944b) (by decide) hA hm' hpc o2 w2 (e := nxt234)
      (x := mergeGrpS 12) rfl rfl e34 (hlow.trans (by rw [Nat.shiftRight_zero, Nat.shiftLeft_zero]))
      (by rw [hlow]; exact hz) hG.it hG.g233 e34 e35 rfl)

/-- **The head** (2940): on to the first full bucket left. -/
theorem head_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hL : LkH hm lvh g0 d1.dmem)
    (hS : Scn hm G j0 v g) (hA : AtX k c X c2940 (PLk c X R Lr g0 d1 hm lvh rest v) g st) :
    Eventually (step1 Host.exe) (AtBkt k c X R Lr g0 d1 hm lvh rest v) st := by
  have hP : PLk c X R Lr g0 d1 hm lvh rest v g st.data := hA.p
  obtain ⟨-, -, -, -, o1, o2⟩ := lk_edges1
  obtain ⟨-, -, -, -, w1, w2, -⟩ := lk_writes
  have hc : (SBool.not (.cmp .eq .W16 (.bin .and .W16 (.var 236) (.var 236)) (.lit 0))).eval (c2940.envAt k g st.data) =
      !decide ((g 236).toNat % 2 ^ 16 = 0) := and16_cond _
  refine At2.walk hp hA wv2940 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
    trivial⟩
  · have hz : (g 236).toNat % 2 ^ 16 ≠ 0 := fun h ↦ by
      have h1 := hc.symm.trans hc'.1
      rw [h] at h1
      exact absurd h1 (by decide)
    exact .done _ (to_bkt he hl hX cutX_lk.2.1 (σ := σ2940) (by decide) hA hm' hpc o1 w1 (e := .var 234) (x := .var 236)
      rfl rfl hS.g234 hS.g236 hz hS.it hS.g233 hS.g234 hS.g235 rfl)
  · have hz : (g 236).toNat % 2 ^ 16 = 0 := Classical.byContradiction fun h ↦ by
      have h1 := hc.symm.trans hc'.1
      rw [decide_eq_false h] at h1
      exact absurd h1 (by decide)
    obtain ⟨hwh, it'⟩ := hS.it.next hL.shape (by rw [← hS.g236]; exact hz)
    have hwh : 16 * (G + 1) + 16 ≤ hm.t.mask + 1 := hwh
    obtain ⟨n1, n2, n3⟩ := grp_num hP.tb.1 (G := G + 1) (by omega)
    have hB := edge_X he hX cutX_lk.2.1 cutX_lk.2.2.1 (σ := []) rfl hA hm' hpc o2 w2
      (fun a h ↦ (no_lim h).elim) (fresh_lk (hm := hm) (lvh := lvh) (v := v) (rest := rest) he hl cutX_lk.2.1 hA
        (w := 235) (n := 16) rfl rfl (fun j hj ↦ rfl) (by decide)
        (by show NoWrap (g 235) 16; rw [hS.g235]; exact n2) (by
          show ∀ i < 16, InRange _ _ (g 235 + BitVec.ofNat 64 i)
          rw [hS.g235]; exact n3))
      (fun q hq ↦ by
        obtain rfl := List.mem_singleton.mp hq
        rw [Env.base_eq (show ((born12 c2944).envAt k (gOf [] (c2940.envAt k g st.data)) st'.data).regions[12]? =
          some (g 235, 16) from rfl)]
        exact (BitVec.add_zero _).symm)
      (fun q hq ↦ by
        rcases List.mem_append.mp hq with hq | hq
        · exact .inl hq
        · obtain rfl := List.mem_singleton.mp hq
          refine .inr (align16 ?_)
          rw [Env.base_eq (show ((born12 c2944).envAt k (gOf [] (c2940.envAt k g st.data)) st'.data).regions[12]? =
            some (g 235, 16) from rfl), hS.g235, n1]
          have := hL.align
          omega)
    exact groups_step hp he hl hX hL _ G _ st' (Nat.le_refl _) ⟨it', hwh, hS.g233, hS.g234, hS.g235⟩ hB

/-- **Past a bucket** (`x` the leaf at 2956 or 2961): the table's `free`, or the head. -/
theorem past_bkt (he : Entry c) (hX : XOff c X R) {A : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA) {j : Nat}
    {S : SState} (hB : Bkt hm G j v g) (hA : AtX k c X A (PLk c X R Lr g0 d1 hm lvh rest (v + 1)) g st)
    (hL : LkH hm lvh g0 d1.dmem)
    (o1 : edgeOk2 [] A c2962 12 S limE = true) (o2 : edgeOk2 σLkNext A c2940 12 S limE = true)
    (hW : writesWithin S [] = true) :
    let cnd : SBool := .cmp .eq .W64 (.bin .sub .W64 (.var 233) (.lit 1)) (.lit 0)
    (∀ st', Match (A.envAt k g st.data) S st'.data → cnd.eval (A.envAt k g st.data) = true →
      st'.pc = Host.addrOf (k + c2962.i) →
      AtX k c X c2962 (PX c X R Lr g0 d1 ([tblk hm.ctrl hm.t.mask] ++ rest)) g st') ∧
    ∀ st', Match (A.envAt k g st.data) S st'.data → cnd.eval (A.envAt k g st.data) = false →
      st'.pc = Host.addrOf (k + c2940.i) → ∃ g', Scn hm G (j + 1) (v + 1) g' ∧
        AtX k c X c2940 (PLk c X R Lr g0 d1 hm lvh rest (v + 1)) g' st' := by
  intro cnd
  have hlen := hL.lenLt
  have hmore := hB.more
  have hc : cnd.eval (A.envAt k g st.data) = decide ((lview hm.t).fullList.length - v = 1) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 233) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [hB.g233, sub1_eq0 (by omega) (by omega)]
  refine ⟨fun st' hm' hc' hpc ↦ ?_, fun st' hm' hc' hpc ↦ ?_⟩
  · have h1 := of_decide_eq_true (hc.symm.trans hc')
    have hA' : AtX k c X A (PX c X R Lr g0 d1 ([tblk hm.ctrl hm.t.mask] ++ rest)) g st := by
      have e : lvRest hm lvh (v + 1) = [] := lvRest_end (by omega)
      unfold PLk at hA
      rwa [e, List.nil_append] at hA
    exact edge_X he hX hT cutX_lk.2.2.2.2.2.1 (σ := []) rfl hA' hm' hpc o1 hW (fun a h ↦ (no_lim h).elim)
      (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq) fun q hq ↦ .inl hq
  · have h1 := of_decide_eq_false (hc.symm.trans hc')
    refine ⟨gOf σLkNext (A.envAt k g st.data), ⟨hB.it (by omega), ?_, hB.g234, hB.g235, hB.g236⟩,
      edge_X he hX hT cutX_lk.2.1 (σ := σLkNext) (by decide) hA hm' hpc o2 hW (fun a h ↦ (no_lim h).elim)
        (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq) fun q hq ↦ .inl hq⟩
    show BinOp.apply .sub .W64 (g 233) (BitVec.ofNat 64 1) = _
    rw [hB.g233]
    apply BitVec.eq_of_toNat_eq
    rw [sub1_toNat (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **A bucket's `Vec` given back** (2956, 2961): then the table's `free` (2962), or the head. -/
theorem lk_bkt_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S)
    (hL : LkH hm lvh g0 d1.dmem) (h : AtBkt k c X R Lr g0 d1 hm lvh rest v st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtX k c X c2962 (PX c X R Lr g0 d1 ([tblk hm.ctrl hm.t.mask] ++ rest)) g' st') ∨
      v + 1 < (lview hm.t).fullList.length ∧ ∃ g' G j, Scn hm G j (v + 1) g' ∧
        AtX k c X c2940 (PLk c X R Lr g0 d1 hm lvh rest (v + 1)) g' st') st := by
  obtain ⟨g, G, j, hB, h238, hA⟩ := h
  have hP : PLk c X R Lr g0 d1 hm lvh rest v g st.data := hA.p
  obtain ⟨o1, o2, o3, o4, o5⟩ := lk_edges3
  obtain ⟨-, -, -, -, -, -, -, -, w1, w2, w3, -⟩ := lk_writes
  obtain ⟨-, -, b3, b4⟩ := bkt_num hP.tb.1 hB.le
  have hmore := hB.more
  -- the bucket's `Vec`
  have hm0 : hm.t.mask ≠ 0 := fun h ↦ by rw [hL.empty h] at hmore; exact Nat.not_lt_zero _ hmore
  obtain ⟨q1, q2, -⟩ := hL.vec hm0 _ hB.le hB.full
  have hb12 : ((born12 c2956).envAt k g st.data).base 12 = linkBucket hm.ctrl (16 * G + j) :=
    (Env.base_eq (show ((born12 c2956).envAt k g st.data).regions[12]? = some (g 238, 32) from rfl)).trans h238
  have word : ∀ {o val : Nat}, o + 8 ≤ 32 → WordAt d1.dmem (linkBucket hm.ctrl (16 * G + j) + BitVec.ofNat 64 o) 8 val →
      ((born12 c2956).envAt k g st.data).load 12 o 8 = BitVec.ofNat 64 val := fun {o val} ho hw ↦ by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb12]
    have : WordAt st.data.dmem (linkBucket hm.ctrl (16 * G + j) + BitVec.ofNat 64 o) 8 val := hw.of_agree fun i hi ↦ by
      rw [addr_add]
      exact hP.get (b4 _ (by omega))
    exact congrArg (BitVec.ofNat 64) this.2
  have hcap := word (o := 8) (by decide) q1
  have hptr := word (o := 16) (by decide) (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at q2
    exact q2)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hcap hptr
  have hc : (SBool.cmp .eq .W64 (.load 12 8 8) (.lit 0)).eval ((born12 c2956).envAt k g st.data) =
      decide ((lvh (16 * G + j)).cap = 0) := by
    show CmpOp.apply .eq .W64 (((born12 c2956).envAt k g st.data).load 12 8 8) (BitVec.ofNat 64 0) = _
    rw [hcap, CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    rfl
  have hcons := lvRest_cons (lvh := lvh) hB.nth
  refine At2.walk hp hA wv2956 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
    fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st1 ⟨hm', hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (hc.symm.trans hc'.2.1)
    have hA' : AtX k c X (born12 c2956) (PLk c X R Lr g0 d1 hm lvh rest (v + 1)) g st := by
      have e : lb lvh (16 * G + j) = [] := by unfold MemDrop.lb VecHdr.block; rw [ite_eq_left h0]
      unfold PLk at hA ⊢
      rwa [hcons, e, List.nil_append] at hA
    exact .done _ (.inl ⟨g, (past_bkt he hX cutX_lk.2.2.2.1 hB hA' hL o1 o2 w1).1 st' hm' hc'.1 hpc⟩)
  · have h0 := of_decide_eq_true (hc.symm.trans hc'.2.1)
    have hA' : AtX k c X (born12 c2956) (PLk c X R Lr g0 d1 hm lvh rest (v + 1)) g st := by
      have e : lb lvh (16 * G + j) = [] := by unfold MemDrop.lb VecHdr.block; rw [ite_eq_left h0]
      unfold PLk at hA ⊢
      rwa [hcons, e, List.nil_append] at hA
    obtain ⟨g', hS, hB'⟩ := (past_bkt he hX cutX_lk.2.2.2.1 hB hA' hL o1 o2 w1).2 st' hm' hc'.1 hpc
    exact .done _ (.inr ⟨hS.it.more, g', G, _, hS, hB'⟩)
  · have h0 := of_decide_eq_false (hc.symm.trans hc'.1)
    have e : lb lvh (16 * G + j) = [((lvh (16 * G + j)).ptr, 4 * (lvh (16 * G + j)).cap.toNat)] := by
      unfold MemDrop.lb VecHdr.block; rw [ite_eq_right h0]
    have hA' : AtX k c X (born12 c2956) (PX c X R Lr g0 d1 ([((lvh (16 * G + j)).ptr, 4 * (lvh (16 * G + j)).cap.toNat)] ++
        (lvRest hm lvh (v + 1) ++ ([tblk hm.ctrl hm.t.mask] ++ rest)))) g st := by
      unfold PLk at hA
      rwa [hcons, e, List.append_assoc] at hA
    have hrdi : reg st1.data .rdi = (lvh (16 * G + j)).ptr :=
      (hm'.regs .rdi _ call_c2956_2.2).trans hptr
    have hdf1 : st1.data.df = false := hm'.df.trans hP.df
    have hrsp1 := drop_rsp cutX_lk.2.2.2.1 hA' hm' call_c2956_2.1
    have hcl := call_X he hl hX cutX_lk.2.2.2.1 (B := c2961) (mB := [(52, 32), (156, 16)]) rfl (p := 12) (by decide) rfl rfl
      (σ := []) rfl hA' hm' hpc rfl (clim := []) o3 w2 (by decide) call_c2956_2.1
      (bounds_X cutX_lk.2.2.2.1 (B := c2961) (mB := []) rfl hA' (fun _ _ ↦ rfl))
      (fun r b n hr hb i hi ↦ by
        have hr' : (rs2 ++ [(238, 32)])[r]?.map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
          have h' : ((born12 c2956).regions g)[r]? = some (b, n) := hb
          rw [Cut.regions_get] at h'
          exact h'
        obtain rfl : r = 12 := by
          by_contra hne
          rw [List.getElem?_eq_none (show (rs2 ++ [(238, 32)]).length ≤ r by show 13 ≤ r; omega)] at hr'
          cases hr'
        have hr'' : some (g 238, 32) = some (b, n) := hr'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr'')
        rw [h238]
        exact ⟨_, tb_mem, b4 i hi⟩)
      (fun _ hrt hpre ↦ free_gives he hX hfree hrt hpre hdf1 hrsp1 hrdi)
    refine hcl.bind fun st2 hA2 ↦ ?_
    have hB2 : Bkt hm G j v (gOf [] ((born12 c2956).envAt k g st.data)) :=
      ⟨hB.it, hB.more, hB.j16, hB.nth, hB.le, hB.full, hB.g233, hB.g234, hB.g235, hB.g236⟩
    obtain ⟨p1, p2⟩ := past_bkt he hX cutX_lk.2.2.2.2.1 hB2 hA2 hL o4 o5 w3
    refine At2.walk hp hA2 wv2961 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ ?_, fun st' ⟨hm', hc', hpc⟩ ↦ ?_,
      trivial⟩
    · exact .done _ (.inl ⟨_, p1 st' hm' hc'.1 hpc⟩)
    · obtain ⟨g', hS, hB'⟩ := p2 st' hm' hc'.1 hpc
      exact .done _ (.inr ⟨hS.it.more, g', G, _, hS, hB'⟩)

/-- **The scan**, by induction on the full buckets left. -/
theorem scan_steps (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S)
    (hL : LkH hm lvh g0 d1.dmem) : ∀ fuel v G j0 g st, (lview hm.t).fullList.length - v = fuel → Scn hm G j0 v g →
      AtX k c X c2940 (PLk c X R Lr g0 d1 hm lvh rest v) g st →
      Eventually (step1 Host.exe) (fun st' ↦
        ∃ g', AtX k c X c2962 (PX c X R Lr g0 d1 ([tblk hm.ctrl hm.t.mask] ++ rest)) g' st') st := by
  intro fuel
  induction fuel with
  | zero => intro v G j0 g st hf hS _; have := hS.it.more; omega
  | succ fuel ih =>
    intro v G j0 g st hf hS hA
    refine (head_step hp he hl hX hL hS hA).bind fun st1 h1 ↦ (lk_bkt_step hp he hl hX hfree hL h1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨-, g', G', j', hS', hA'⟩
    · exact .done _ h2
    · exact ih (v + 1) G' j' g' st2 (by omega) hS' hA'

/-- **The table's `free`** (2962). -/
theorem c2962_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S)
    (hL : LkH hm lvh g0 d1.dmem)
    (hA : AtX k c X c2962 (PX c X R Lr g0 d1 ([tblk hm.ctrl hm.t.mask] ++ rest)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2974 (PX c X R Lr g0 d1 rest) g st') st := by
  have hP : PLk c X R Lr g0 d1 { hm with lv := [] } (fun _ ↦ ⟨0, 0⟩) rest (lview hm.t).fullList.length g st.data := by
    have : lvRest { hm with lv := [] } (fun _ ↦ ⟨0, 0⟩) (lview hm.t).fullList.length = [] := lvRest_end (Nat.le_refl _)
    unfold PLk
    rw [this, List.nil_append]
    exact hA.p
  obtain ⟨hnw, h0⟩ : NoWrap (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 ∧ (tblk hm.ctrl hm.t.mask).1 ≠ 0 := hP.tb
  obtain ⟨n1, n2⟩ := tblk_num hnw
  have hc0 := hm.ctrl.isLt
  have h29 : g 229 = BitVec.ofNat 64 hm.t.mask := (hA.p.ghosts 229 (by decide)).trans hL.g229
  have h28 : g 228 = hm.ctrl := (hA.p.ghosts 228 (by decide)).trans hL.g228
  have hpos : 0 < (tblk hm.ctrl hm.t.mask).1.toNat :=
    Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hsz : (tblk hm.ctrl hm.t.mask).1.toNat + (33 * (hm.t.mask + 1) + 16) ≤ 2 ^ 64 := hnw
  have hs : BinOp.apply .shl .W64 (g 229) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * hm.t.mask) := by
    rw [h29, shl5 _ (by omega)]
  have hdead : (SBool.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.var 229) (.lit 5)) (.var 229))
      (.lit 18446744073709551567)).eval (c2962.envAt k g st.data) = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 229) (BitVec.ofNat 64 5)) (g 229))
      (BitVec.ofNat 64 18446744073709551567) = false
    rw [hs, h29]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, cmp_eq_nat (by omega) (by decide), decide_eq_false_iff_not]
    omega
  have hrdi : (Sym.bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.var 228)
      (.bin .shl .W64 (.var 229) (.lit 5)))).eval (c2962.envAt k g st.data) = (tblk hm.ctrl hm.t.mask).1 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64 (g 228)
      (BinOp.apply .shl .W64 (g 229) (BitVec.ofNat 64 5))) = _
    rw [hs, h28]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (18446744073709551584 : Nat) = 2 ^ 64 - 32 by norm_num, lit_add (by decide) (by decide), sub_sub_ofNat,
      show 32 * hm.t.mask + 32 = 32 * (hm.t.mask + 1) by ring]
    rfl
  have a1 : DropA c2962 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2 : DropA c2974 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w⟩ := lk_writes
  refine At2.walk hp hA wv2962 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (hdead.symm.trans hc.1) (by decide)
  · have hP1 := PX.leaf he hX a1 hA hm' w
    exact drop_call he hl hX a1 (a2.to rfl) (fb := [tblk hm.ctrl hm.t.mask]) hA hm' hpc rfl (clim := []) ok_c2962.2 w
      (by decide) call_c2962_1.1 fun _ hrt hpre ↦ free_gives he hX hfree hrt hpre hP1.df
        (drop_rsp a1.cutX hA hm' call_c2962_1.1) ((hm'.regs .rdi _ call_c2962_1.2).trans hrdi)

/-- **The links' table dropped** (2922 to 2974): each full bucket's `Vec`, then the table. -/
theorem end_links (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S)
    (hL : LkH hm lvh g0 d1.dmem)
    (hA : AtX k c X c2922 (PX c X R Lr g0 d1 (hm.lv ++ (ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask ++ rest)))
      g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtX k c X c2974 (PX c X R Lr g0 d1 rest) g' st') st := by
  have hP := hA.p
  have h28 : g 228 = hm.ctrl := (hP.ghosts 228 (by decide)).trans hL.g228
  have h29 : g 229 = BitVec.ofNat 64 hm.t.mask := (hP.ghosts 229 (by decide)).trans hL.g229
  have h30 : g 230 = BitVec.ofNat 64 (lview hm.t).fullList.length := (hP.ghosts 230 (by decide)).trans hL.g230
  obtain ⟨o1, o2, o3, o4, -⟩ := lk_edges1
  obtain ⟨w1, w2, w3, w4, -⟩ := lk_writes
  have z29 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 229) (.var 229)) (.lit 0)).eval (c2922.envAt k g st.data) =
      decide (hm.t.mask = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 229) (g 229)) (BitVec.ofNat 64 0) = _
    rw [MemDrop.and_self_eq0, h29, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL.maskLt]
  have z30 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 230) (.var 230)) (.lit 0)).eval (c2922.envAt k g st.data) =
      decide ((lview hm.t).fullList.length = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 230) (g 230)) (BitVec.ofNat 64 0) = _
    rw [MemDrop.and_self_eq0, h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL.lenLt]
  refine At2.walk hp hA wv2922 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm', hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm', hc, hpc⟩ ↦ ?_, fun st' ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the static empty table
    have h0 := of_decide_eq_true (z29.symm.trans hc.1)
    have hA' : AtX k c X c2922 (PX c X R Lr g0 d1 rest) g st := by
      rwa [hL.lv, hL.empty h0, h0, MemDrop.block_zero, List.flatMap_nil, List.nil_append, List.nil_append] at hA
    exact .done _ ⟨_, edge_X he hX cutX_lk.2.2.2.2.2.2.1 cutX_lk.2.2.2.2.2.2.2 (σ := []) rfl hA' hm' hpc o1 w1
      (fun a h ↦ (no_lim h).elim) (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq) fun q hq ↦ .inl hq⟩
  · -- no full bucket
    have h0 := of_decide_eq_false (z29.symm.trans hc.2.1)
    have h1 := List.eq_nil_of_length_eq_zero (of_decide_eq_true (z30.symm.trans hc.1))
    have hA' : AtX k c X c2922 (PX c X R Lr g0 d1 ([tblk hm.ctrl hm.t.mask] ++ rest)) g st := by
      rwa [hL.lv, h1, MemDrop.block_eq h0, List.flatMap_nil, List.nil_append] at hA
    exact (c2962_step hp he hl hX hfree hL (edge_X he hX cutX_lk.2.2.2.2.2.2.1 cutX_lk.2.2.2.2.2.1 (σ := []) rfl hA' hm' hpc
      o2 w2 (fun a h ↦ (no_lim h).elim) (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      fun q hq ↦ .inl hq)).mono fun _ h ↦ ⟨_, h⟩
  · -- the scan
    have h0 := of_decide_eq_false (z29.symm.trans hc.2.1)
    have h1 := of_decide_eq_false (z30.symm.trans hc.1)
    have hA' : AtX k c X c2922 (PLk c X R Lr g0 d1 hm lvh rest 0) g st := by
      unfold PLk
      rw [hL.rest0]
      rwa [MemDrop.block_eq h0] at hA
    have hnw := (show PLk c X R Lr g0 d1 hm lvh rest 0 g st.data from hA'.p).tb.1
    obtain ⟨n1, n2, n3⟩ := grp_num hnw (G := 0) (by omega)
    rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at n2 n3
    have hB := edge_X he hX cutX_lk.2.2.2.2.2.2.1 cutX_lk.1 (σ := []) rfl hA' hm' hpc o3 w3
      (fun a h ↦ (no_lim h).elim) (fresh_lk (hm := hm) (lvh := lvh) (v := 0) (rest := rest) he hl cutX_lk.2.2.2.2.2.2.1 hA'
        (w := 228) (n := 16) rfl rfl (fun j hj ↦ rfl) (by decide)
        (by show NoWrap (g 228) 16; rw [h28]; exact n2) (by
          show ∀ i < 16, InRange _ _ (g 228 + BitVec.ofNat 64 i)
          rw [h28]; exact n3))
      (fun q hq ↦ by
        obtain rfl := List.mem_singleton.mp hq
        rw [Env.base_eq (show ((born12 c2930).envAt k (gOf [] (c2922.envAt k g st.data)) st'.data).regions[12]? =
          some (g 228, 16) from rfl)]
        exact (BitVec.add_zero _).symm)
      (fun q hq ↦ by
        rcases List.mem_append.mp hq with hq | hq
        · exact .inl hq
        · obtain rfl := List.mem_singleton.mp hq
          refine .inr (align16 ?_)
          rw [Env.base_eq (show ((born12 c2930).envAt k (gOf [] (c2922.envAt k g st.data)) st'.data).regions[12]? =
            some (g 228, 16) from rfl), h28]
          exact hL.align)
    have hB : AtX k c X (born12 c2930) (PLk c X R Lr g0 d1 hm lvh rest 0) g st' := hB
    have hP2 : PLk c X R Lr g0 d1 hm lvh rest 0 g st'.data := hB.p
    refine (?_ : Eventually (step1 Host.exe) (fun s ↦ ∃ g', Scn hm 0 0 0 g' ∧
      AtX k c X c2940 (PLk c X R Lr g0 d1 hm lvh rest 0) g' s) st').bind fun s ⟨g', hS, hA2⟩ ↦
        (scan_steps hp he hl hX hfree hL _ 0 0 0 g' s rfl hS hA2).bind fun s2 ⟨g2, hA3⟩ ↦
          (c2962_step hp he hl hX hfree hL hA3).mono fun _ h ↦ ⟨_, h⟩
    refine At2.walk hp hB wv2930 ⟨trivial, trivial⟩ ⟨fun s ⟨hm2, _, hpc2⟩ ↦ .done _ ?_, trivial⟩
    have hb12 : ((born12 c2930).envAt k g st'.data).base 12 = hm.ctrl :=
      (Env.base_eq (show ((born12 c2930).envAt k g st'.data).regions[12]? = some (g 228, 16) from rfl)).trans h28
    have hctrl : CtrlAt ((born12 c2930).envAt k g st'.data) 12 (lview hm.t) (16 * 0) := fun j hj ↦ by
      have := hP2.ctrl hL h0 (G := 0) (by omega) hj
      rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at this
      rw [hb12]
      exact this
    refine ⟨gOf σ2930 ((born12 c2930).envAt k g st'.data), ⟨.start (Nat.pos_of_ne_zero h1), h30, ?_, ?_, ?_⟩,
      edge_X he hX cutX_lk.1 cutX_lk.2.1 (σ := σ2930) (by decide) hB hm2 hpc2 o4 w4 (fun a h ↦ (no_lim h).elim)
        (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq) fun q hq ↦ .inl hq⟩
    · show g 228 = _
      rw [h28]
      exact (BitVec.sub_zero _).symm
    · show BinOp.apply .add .W64 (g 228) (BitVec.ofNat 64 16) = _
      rw [h28]
      simp only [BinOp.apply, low_W64, ext_W64]
    · exact (notGrp_low16 hL.shape (Nat.zero_le _) hctrl).trans (by rw [Nat.shiftRight_zero, Nat.shiftLeft_zero])

#guard_axioms end_links

end

end ProverX64V3Clmul.Execute.ExecOnce
