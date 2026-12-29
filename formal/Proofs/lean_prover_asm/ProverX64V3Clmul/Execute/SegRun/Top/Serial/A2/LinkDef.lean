module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.OwnCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabScan
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the links' table, and its scan's invariant

`unseen_is_empty`'s first half: no key of `m.links` is in the own ranges.

- `LinkL`: the links' table where the steps start: its words, control bytes and keys; `LinkL.words`, `.group`, `.key`
  read them now, with the windows;
- `LSc`: the scan over the full buckets (32 bytes each), ghosts 293 to 296; `LBk`: the bucket the mask gives (297, 298);
- `Px.nextRo`: a leaf without writes to a template with read-only windows;
- `lt32_eval`, `ge32_eval`, `half_eval`: the comparisons of `u32`s.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Hints (inRange_off0 inRange_off)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It lit_add sub_sub_ofNat ctzShl)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits iter_ctz ctz32_apply)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (tz)

@[expose] public section

/-- **The links' table where the steps start** (`T` its view): the control pointer and the items in the `Mem`, the
aligned control bytes, each full bucket's key; its block is the objects', or it is a static empty group. -/
structure LinkL [Host] (X : Px a2Fx) (ctrl : BitVec 64) (T : RawTable Nat Cell) : Prop where
  ptr : WordAt X.d0 (X.c.ma + 696#64) 8 ctrl.toNat
  items : WordAt X.d0 (X.c.ma + 720#64) 8 T.fullList.length
  align : ctrl.toNat % 16 = 0
  shape : T.Shape
  bytes : ∀ i < T.mask + 16, X.d0.get? (ctrl + BitVec.ofNat 64 i) = some (T.ctrl i)
  key : ∀ i ≤ T.mask, T.Full i → WordAt X.d0 (ctrl - BitVec.ofNat 64 (32 * (i + 1))) 4 (T.key i)
  blk : T.mask ≠ 0 → tabBlk 32 ctrl T.mask ∈ X.bl
  static : T.mask = 0 → T.fullList = [] ∧ NoWrap ctrl 16 ∧
    ∀ i < 16, Safe X.c X.σ0 X.d0 (ctrl + BitVec.ofNat 64 i) ∧ Out X.c (ctrl + BitVec.ofNat 64 i)

/-- **The scan in group `G` from bit `j0`**, `v` full buckets passed, none with a `bad` key, `u` items taken off the
count. -/
structure LSc (T : RawTable Nat Cell) (bad : Nat → Prop) (ctrl : BitVec 64) (g : Nat → BitVec 64) (G j0 v u : Nat) :
    Prop where
  le : v ≤ T.fullList.length
  it : v < T.fullList.length → It T G j0 v
  items : g 294 = BitVec.ofNat 64 (T.fullList.length - u)
  mask : (g 295).toNat % 2 ^ 16 = fullBits T G >>> j0 <<< j0
  bend : g 293 = ctrl - BitVec.ofNat 64 (512 * G)
  next : g 296 = ctrl + BitVec.ofNat 64 (16 * (G + 1))
  done : ∀ i ∈ T.fullList.take v, ¬ bad (T.key i)

/-- **The bucket the mask gives**: its end 297, its key's address 298. -/
structure LBk (T : RawTable Nat Cell) (ctrl : BitVec 64) (g : Nat → BitVec 64) (G v i : Nat) : Prop where
  lt : v < T.fullList.length
  nz : (g 295).toNat % 2 ^ 16 ≠ 0
  idx : i = 16 * G + tz (g 295)
  fin : g 297 = ctrl - BitVec.ofNat 64 (32 * i)
  win : g 298 = ctrl - BitVec.ofNat 64 (32 * (i + 1))

/-- `u32` `k` is one of `lo..hi`. -/
def inR (lo hi k : Nat) : Prop := lo ≤ k ∧ k < hi

end

public section

/-! ## The scan's moves -/

section

variable {T : RawTable Nat Cell} {bad : Nat → Prop} {ctrl : BitVec 64} {g g' : Nat → BitVec 64} {G j0 v u i : Nat}

/-- One item more off the count. -/
theorem LSc.take (S : LSc T bad ctrl g G j0 v v) (hv : v < T.fullList.length)
    (e1 : g' 294 = g 294 - BitVec.ofNat 64 1) (e2 : g' 295 = g 295) (e3 : g' 293 = g 293) (e4 : g' 296 = g 296) :
    LSc T bad ctrl g' G j0 v (v + 1) := by
  refine ⟨S.le, S.it, ?_, by rw [e2]; exact S.mask, e3.trans S.bend, e4.trans S.next, S.done⟩
  rw [e1, S.items, show T.fullList.length - v = T.fullList.length - (v + 1) + 1 by omega, BitVec.ofNat_add,
    BitVec.add_sub_cancel]

/-- **The iterator's bucket**, and the mask past it. -/
theorem LBk.facts (S : LSc T bad ctrl g G j0 v u) (B : LBk T ctrl g G v i) :
    T.fullList[v]? = some i ∧ i ≤ T.mask ∧ T.Full i ∧
      (v + 1 < T.fullList.length → It T G (tz (g 295) + 1) (v + 1)) ∧
      (BinOp.apply .and .W32 (g 295) (BinOp.apply .sub .W32 (g 295) (BitVec.ofNat 64 1))).toNat % 2 ^ 16 =
        fullBits T G >>> (tz (g 295) + 1) <<< (tz (g 295) + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := iter_ctz S.mask B.nz
  have I := S.it B.lt
  obtain ⟨c1, c2, c3⟩ := I.cur h1 h2 h3 h4
  rw [show 16 * G + ((g 295).setWidth 32).ctz.toNat = i from B.idx.symm] at c1 c2 c3
  exact ⟨c1, c2, c3, fun hmore ↦ I.after h1 h2 h4 (c1.trans (congrArg some B.idx)) hmore, h5⟩

/-- **Past a bucket whose key is not bad.** -/
theorem LSc.pass (S : LSc T bad ctrl g G j0 v (v + 1)) (B : LBk T ctrl g G v i) (hc : ¬ bad (T.key i))
    (e1 : g' 294 = g 294)
    (e2 : g' 295 = BinOp.apply .and .W32 (g 295) (BinOp.apply .sub .W32 (g 295) (BitVec.ofNat 64 1)))
    (e3 : g' 293 = g 293) (e4 : g' 296 = g 296) : LSc T bad ctrl g' G (tz (g 295) + 1) (v + 1) (v + 1) := by
  obtain ⟨h1, -, -, h5, h6⟩ := B.facts S
  refine ⟨B.lt, h5, e1.trans S.items, by rw [e2]; exact h6, e3.trans S.bend, e4.trans S.next, fun x hx ↦ ?_⟩
  rw [List.take_add_one, h1, Option.toList_some] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact S.done x hx
  · rw [List.mem_singleton.mp hx]
    exact hc

/-- **The next group.** -/
theorem LSc.nextGroup (S : LSc T bad ctrl g G j0 v (v + 1)) (hs : T.Shape) (hv : v < T.fullList.length)
    (hz : fullBits T G >>> j0 <<< j0 = 0) (e1 : g' 294 = g 294) (e2 : (g' 295).toNat % 2 ^ 16 = fullBits T (G + 1))
    (e3 : g' 293 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551104) (g 293))
    (e4 : g' 296 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 296)) :
    LSc T bad ctrl g' (G + 1) 0 v (v + 1) := by
  refine ⟨S.le, fun _ ↦ ((S.it hv).next hs hz).2, e1.trans S.items, ?_, ?_, ?_, S.done⟩
  · rw [e2, Nat.shiftRight_zero, Nat.shiftLeft_zero]
  · have h512 : BitVec.ofNat 64 18446744073709551104 + g 293 = g 293 - BitVec.ofNat 64 512 :=
      lit_add (k := 512) (by decide) (by norm_num) (g 293)
    show _ = ctrl - BitVec.ofNat 64 (512 * G + 512)
    rw [e3, ProverX64V3Clmul.Trace.add_apply, h512, S.bend, sub_sub_ofNat]
  · show _ = ctrl + BitVec.ofNat 64 (16 * (G + 1) + 16)
    rw [e4, ProverX64V3Clmul.Trace.add_apply, S.next, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The bucket from the mask.** -/
theorem LBk.mk' (S : LSc T bad ctrl g G j0 v u) (hv : v < T.fullList.length) (hnz : (g 295).toNat % 2 ^ 16 ≠ 0)
    (h1 : g 297 = BinOp.apply .sub .W64 (g 293) (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (g 295)) (BitVec.ofNat 64 5)))
    (h2 : g 298 = BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (g 293)
      (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (g 295)) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 32)) :
    LBk T ctrl g G v (16 * G + tz (g 295)) := by
  obtain ⟨-, hlt, -⟩ := iter_ctz S.mask hnz
  have e : BinOp.apply .sub .W64 (g 293) (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (g 295)) (BitVec.ofNat 64 5)) =
      ctrl - BitVec.ofNat 64 (32 * (16 * G + tz (g 295))) := by
    rw [ctz32_apply, ctzShl _ hlt, Merge.sub_apply64, S.bend, sub_sub_ofNat]
    show _ = ctrl - BitVec.ofNat 64 (32 * (16 * G + ((g 295).setWidth 32).ctz.toNat))
    congr 2
    ring
  refine ⟨hv, hnz, rfl, h1.trans e, h2.trans ?_⟩
  rw [e, Merge.sub_apply64, sub_sub_ofNat]
  congr 2

end

/-! ## Comparisons of `u32`s -/

section

variable [Kraken.Labels] {E : Env} {x y : Sym} {a b : Nat}

omit [Kraken.Labels] in
theorem low32_of (a : Nat) : low .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `x < y`. -/
theorem lt32_eval (hx : x.eval E = BitVec.ofNat 64 a) (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (SBool.cmp .ult .W32 x y).eval E = decide (a < b) := by
  show CmpOp.apply .ult .W32 (x.eval E) (y.eval E) = _
  rw [hx, hy]
  exact ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.ult32 (low32_of a) (low32_of b) ha hb

/-- `x > y` (`ja`). -/
theorem gt32_eval (hx : x.eval E = BitVec.ofNat 64 a) (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (SBool.and (.not (.cmp .ult .W32 x y)) (.not (.cmp .eq .W32 x y))).eval E = decide (b < a) := by
  have e : (SBool.cmp .eq .W32 x y).eval E = decide (a = b) := by
    show CmpOp.apply .eq .W32 (x.eval E) (y.eval E) = _
    rw [hx, hy, Merge.eq32_apply ha hb]
  show ((!(SBool.cmp .ult .W32 x y).eval E) && (!(SBool.cmp .eq .W32 x y).eval E)) = _
  rw [lt32_eval hx hy ha hb, e, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The `u32`s of a word of two. -/
theorem half_eval {j : Nat} (h : E.vars j = pair32 a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (Sym.un (.bytes 0 4) .W64 (.var j)).eval E = BitVec.ofNat 64 a ∧
      (Sym.un (.bytes 4 4) .W64 (.var j)).eval E = BitVec.ofNat 64 b := by
  have hn : (E.vars j).toNat = a + 2 ^ 32 * b := by rw [h, pair_toNat ha hb]
  have key : ∀ t, (UnOp.apply (.bytes t 4) .W64 (E.vars j)).toNat = (E.vars j).toNat / 2 ^ (8 * t) % 2 ^ 32 := fun t ↦ by
    show (BitVec.ofNat 64 ((E.vars j).toNat / 2 ^ (8 * t) % 2 ^ 32)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))]
  constructor
  · apply BitVec.eq_of_toNat_eq
    show (UnOp.apply (.bytes 0 4) .W64 (E.vars j)).toNat = _
    rw [key, hn, BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    show (UnOp.apply (.bytes 4 4) .W64 (E.vars j)).toNat = _
    rw [key, hn, BitVec.toNat_ofNat]
    omega

end

variable [Host] {X : Px a2Fx} {nb xb : List Region} {g : Nat → BitVec 64} {st st' : MachineState} {σ : RtState}
  {d : DataMem} {ctrl : BitVec 64} {T : RawTable Nat Cell} {A B : Cut2} {Q Q' : (Nat → BitVec 64) → DataMem → Prop}

/-! ## The table now -/

/-- The table's words in the `Mem`. -/
theorem LinkL.words (L : LinkL X ctrl T) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) :
    WordAt d (X.c.ma + BitVec.ofNat 64 696) 8 ctrl.toNat ∧ WordAt d (X.c.ma + BitVec.ofNat 64 720) 8 T.fullList.length := by
  have key : ∀ {o v : Nat}, o + 8 ≤ WalkMem.memBytes → WordAt X.d0 (X.c.ma + BitVec.ofNat 64 o) 8 v →
      WordAt d (X.c.ma + BitVec.ofNat 64 o) 8 v := fun ho h ↦ h.of_agree fun i hi ↦
    hS.eq (hX.sofar.obj_safe hX.layout (r := (X.c.ma, WalkMem.memBytes)) (by simp [objRegions]) (inRange_off (by omega)))
  exact ⟨key (by decide) L.ptr, key (by decide) L.items⟩

/-- A table with a full bucket has a block. -/
theorem LinkL.mask_ne (L : LinkL X ctrl T) {v : Nat} (hv : v < T.fullList.length) : T.mask ≠ 0 := fun h ↦ by
  rw [(L.static h).1] at hv
  exact absurd hv (Nat.not_lt_zero v)

/-- **A window of the block**, its bytes as they were. -/
theorem LinkL.win (L : LinkL X ctrl T) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d)
    (h0 : T.mask ≠ 0) {x sz : Nat} (hsz : 0 < sz) (hx : x + sz ≤ 32 * (T.mask + 1) + T.mask + 1 + 16) :
    Win X.c d (ctrl - BitVec.ofNat 64 (32 * (T.mask + 1)) + BitVec.ofNat 64 x) sz ∧
      ∀ i < sz, d.get? (ctrl - BitVec.ofNat 64 (32 * (T.mask + 1)) + BitVec.ofNat 64 x + BitVec.ofNat 64 i) =
        X.d0.get? (ctrl - BitVec.ofNat 64 (32 * (T.mask + 1)) + BitVec.ofNat 64 x + BitVec.ofNat 64 i) := by
  have hb : (ctrl - BitVec.ofNat 64 (32 * (T.mask + 1)), 32 * (T.mask + 1) + T.mask + 1 + 16) ∈ X.bl ++ X.own :=
    List.mem_append_left _ (L.blk h0)
  exact ⟨(live_win hX.layout hS.sofar (List.mem_append_right _ hb) hsz hx).1, fun i hi ↦
    hS.eq (lv_safe hX.sofar ⟨_, hb, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)⟩)⟩

/-- **Group `G`**: its window and its control bytes. -/
theorem LinkL.group (L : LinkL X ctrl T) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) {G : Nat}
    (hG : G = 0 ∨ T.mask ≠ 0 ∧ 16 * G + 16 ≤ T.mask + 1) : Win X.c d (ctrl + BitVec.ofNat 64 (16 * G)) 16 ∧
      ∀ i < 16, d.get? (ctrl + BitVec.ofNat 64 (16 * G) + BitVec.ofNat 64 i) = some (T.ctrl (16 * G + i)) := by
  have hle : ∀ i < 16, 16 * G + i < T.mask + 16 := fun i hi ↦ by omega
  have hb0 : ∀ i < 16, X.d0.get? (ctrl + BitVec.ofNat 64 (16 * G) + BitVec.ofNat 64 i) = some (T.ctrl (16 * G + i)) :=
    fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact L.bytes _ (hle i hi)
  by_cases h0 : T.mask = 0
  · obtain rfl : G = 0 := hG.resolve_right fun h ↦ h.1 h0
    obtain ⟨-, hw, hs⟩ := L.static h0
    have e : ctrl + BitVec.ofNat 64 (16 * 0) = ctrl := BitVec.add_zero ctrl
    rw [e] at hb0 ⊢
    have hk : ∀ i < 16, d.get? (ctrl + BitVec.ofNat 64 i) = X.d0.get? (ctrl + BitVec.ofNat 64 i) := fun i hi ↦ hS.eq
        (hs i hi).1
    exact ⟨⟨fun i hi ↦ (hS.safe (hs i hi).1).1.2, hw, by decide, fun i hi ↦ (hs i hi).2⟩, fun i hi ↦
      (hk i hi).trans (hb0 i hi)⟩
  · obtain ⟨w, k⟩ := L.win hX hS h0 (x := 32 * (T.mask + 1) + 16 * G) (sz := 16) (by decide) (by omega)
    rw [Merge.sub_add_off] at w k
    exact ⟨w, fun i hi ↦ (k i hi).trans (hb0 i hi)⟩

/-- **Bucket `i`'s key** and its window. -/
theorem LinkL.keyAt (L : LinkL X ctrl T) (hX : X.Ok) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d)
    (h0 : T.mask ≠ 0) {i : Nat} (hi : i ≤ T.mask) (hf : T.Full i) :
    WordAt d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) 4 (T.key i) ∧ Win X.c d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) 4 := by
  have h1 : 32 * (i + 1) ≤ 32 * (T.mask + 1) := Nat.mul_le_mul_left _ (by omega)
  have hk := L.key i hi hf
  rw [SegWalk.sub_eq_base_add ctrl h1] at hk ⊢
  obtain ⟨w, k⟩ := L.win hX hS h0 (x := 32 * (T.mask + 1) - 32 * (i + 1)) (sz := 4) (by decide) (by omega)
  exact ⟨hk.of_agree k, w⟩

/-! ## A leaf without writes -/

/-- **A leaf without writes to a template whose windows `ws` are read-only.** -/
theorem Px.nextRo (hX : X.Ok) (hA : X.At A nb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    {ws : List (Nat × Nat)} (hrs : B.rs = baseRs ++ ws) {ro : List Nat} (hro : B.ro = baseRo ++ ro)
    (hborn : ∀ i < ws.length, 13 + i ∈ B.born) (hin : ∀ i < ws.length, 13 + i ∈ B.ro) {bd : List (Sym × Nat)}
    (hbd : B.bounds = spillAligned ++ bd) {S : SState} (hm : Match (A.envAt X.c.k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (X.c.k + B.i)) {σs : List (Nat × Sym)} (hσ : σFree a2Fx σs = true)
    (hok : edgeOk2 σs A B 13 S [] = true) (hcv : (A.dirty ++ []).all (covered σs [] A B) = true)
    (hW : ∀ q ∈ ws, Win X.c st.data.dmem (gOf σs (A.envAt X.c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) =
      (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd, (q.1.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σs (A.envAt X.c.k g st.data)) st.data.dmem) :
    X.At B nb Q' (gOf σs (A.envAt X.c.k g st.data)) st' := by
  have hd' : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes hok))
  refine Px.next hX hA hA0 hrs hro hborn hbd hm hpc hσ (limF := []) hok hcv (by decide)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun _ _ _ ↦ ⟨Wins.ro (fun w hw ↦ ?_) (by rwa [List.length_map]), hal,
      fun q hq ↦ .inr (hbds q hq)⟩) fun _ _ _ _ ↦ by rw [hd']; exact hQ
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  rw [hd']
  exact hW q hq

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
