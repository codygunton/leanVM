module

public import ProverAsm.Bus.X64.Products.Split.Cfg
public import ProverAsm.Bus.X64.Products.Round.Frame
public import ProverAsm.Bus.X64.Products.Kit.PathEq
public import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# `SplitEq::new` in `prove_products_with`, from its first call to the return of the last

- `HR`, `HW`: the registers and the words of a cut have the values of the ghosts, which are the same at all cuts (`vals`).
- `lanes_run`: the copy of the low factors, eight at a time, their lanes in columns.
- `split_run`: from the call of `eq_table` for the low coordinates to the return of the one for the high ones, at any place `C` whose code the kernel checked. `SplitMem` is what is in memory then, and `weights_at` the
  `SplitEq` from it and its ten words.
-/

namespace ProverAsm.Bus.X64.Products.Split

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Products.Round (limbWord limb_word es_one es_part x8_of_words x8_keep eightsS_eval bytesS_eval joinS_eval ofNat_of_toNat sub_apply)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The values of the ghosts 18 to 24**: the base `a` of the coordinates' address, their count `n`, the number `b` of the low ones, the address `b1` and the number `s` of the low factors, the block `q` for them eight at a time. -/
def vals (a n : BitVec 64) (b : Nat) (b1 : BitVec 64) (s : Nat) (q : BitVec 64) : List (BitVec 64) := [a, n, BitVec.ofNat 64 b, b1, BitVec.ofNat 64 s, BitVec.ofNat 64 (s / 8), q]

/-- The registers `l` have the values `vs` of their ghosts. -/
def HR (vs : List (BitVec 64)) (l : Held) (m : MachineData) : Prop := ∀ x ∈ l, reg m x.1 = vs.getD (x.2 - 18) 0

/-- The words `l` of the frame have the values `vs` of their ghosts. -/
def HW (m0 : MachineData) (vs : List (BitVec 64)) (l : HeldW) (m : MachineData) : Prop := ∀ x ∈ l, FW m0 m x.1 (vs.getD (x.2 - 18) 0).toNat

/-- **The block `e` for `s` factors, eight at a time.** -/
structure EightOk (e : Buf) (s : Nat) : Prop where
  cap : e.cap = s / 8
  ne : e.ptr ≠ 0
  aligned : e.ptr.toNat % 64 = 0
  wrap : NoWrap e.ptr (192 * e.cap)

/-- **The factors in memory**: those of the low coordinates `zs` at `b1`, those of the high ones `ws` at `b2`, and the low ones eight at a time in `e`. -/
structure SplitMem (d : DataMem) (zs ws : List E) (b1 b2 : BitVec 64) (e : Buf) : Prop where
  eight : EightOk e (2 ^ zs.length)
  low : EsAt d b1 (eqTable zs).toList
  high : EsAt d b2 (eqTable ws).toList
  lanes : ∀ u < e.cap, X8At d (off e.ptr (192 * u)) fun q ↦ (eqTable zs).getD (8 * u + q) 0
  ok1 : b1 ≠ 0 ∧ b1.toNat % 8 = 0
  ok2 : b2 ≠ 0 ∧ b2.toNat % 8 = 0

end

/-! ## The ghosts -/

/-- The ghosts from 25 on: RAX, RCX, the regions of a turn of the copy, the GOT slot, the words of the group `i`. -/
def rest [Kraken.Labels] (rax rcx x1 x2 : BitVec 64) (lo : Array E) (i : Nat) : List (BitVec 64) :=
  [rax, rcx, x1, x2, gotAddr "posix_memalign"] ++ (List.range 24).map fun w ↦ limbWord (lo.getD (8 * i + w / 3) 0) ⟨w % 3, Nat.mod_lt _ (by decide)⟩

section
variable {m0 m m' : MachineData} {a n b1 q q' : BitVec 64} {b s : Nat} {l l' : Held} {w w' : HeldW} {vs r : List (BitVec 64)}

theorem val_below {i : Nat} (h1 : 18 ≤ i) (h2 : i < 25) : ghosts m0 (vals a n b b1 s q ++ r) i = (vals a n b b1 s q).getD (i - 18) 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = 18 + j := ⟨i - 18, by omega⟩
  have hj : j < 7 := by omega
  rw [ghosts, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem val_any {i : Nat} (h2 : i < 24) : (vals a n b b1 s q).getD (i - 18) 0 = (vals a n b b1 s q').getD (i - 18) 0 := by
  have hj : i - 18 < 6 := by omega
  generalize i - 18 = j at hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem val_first {i : Nat} {b1' : BitVec 64} {s' : Nat} (h2 : i < 21) : (vals a n b b1 s q).getD (i - 18) 0 = (vals a n b b1' s' q').getD (i - 18) 0 := by
  have hj : i - 18 < 3 := by omega
  generalize i - 18 = j at hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ => rfl

theorem below_at {k : Nat} (h : SpC.below l k = true) {x : Reg64 × Nat} (hx : x ∈ l) : 18 ≤ x.2 ∧ x.2 < k ∧ calleeSaved x.1 = true := by
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem belowW_at {k : Nat} {L : List (Nat × Nat)} (h : SpC.belowW w k L = true) {x : Nat × Nat} (hx : x ∈ w) : 18 ≤ x.2 ∧ x.2 < k ∧ clear L x.1 8 = true ∧ x.1 + 8 ≤ 3072 := by
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem HR.any (h : HR (vals a n b b1 s q) l m) (hl : ∀ x ∈ l, x.2 < 24) : HR (vals a n b b1 s q') l m := fun x hx ↦ (h x hx).trans (val_any (hl x hx))

theorem HW.any (h : HW m0 (vals a n b b1 s q) w m) (hl : ∀ x ∈ w, x.2 < 24) : HW m0 (vals a n b b1 s q') w m := fun x hx ↦ by rw [← val_any (q := q) (hl x hx)]; exact h x hx

theorem HW.keep {L : List (Nat × Nat)} (h : HW m0 vs w m) (hf : FrSame m0 L m.dmem m'.dmem) (hl : ∀ x ∈ w, clear L x.1 8 = true ∧ x.1 + 8 ≤ 3072) : HW m0 vs w m' := fun x hx ↦ hf.word (hl x hx).1 (hl x hx).2 (h x hx)

/-- The registers of a path. -/
theorem regs_out {env : Env} {v : Nat → Sym} [Kraken.Labels] (h : AllOf (fun p : Reg64 × Sym ↦ reg m p.1 = p.2.eval env) (SpC.regsBy v l)) (hv : ∀ x ∈ l, (v x.2).eval env = vs.getD (x.2 - 18) 0) : HR vs l m := fun x hx ↦
  (mem_of_allOf h (List.mem_map.mpr ⟨x, hx, rfl⟩)).trans (hv x hx)

/-- The words of a path. -/
theorem words_out {env : Env} {v : Nat → Sym} [Kraken.Labels] (h : AllOf (fun x : Nat × Sym ↦ WordAt m.dmem (gf m0 x.1) 8 (x.2.eval env).toNat) (SpC.wordsBy v w)) (hv : ∀ x ∈ w, (v x.2).eval env = vs.getD (x.2 - 18) 0) :
    HW m0 vs w m := fun x hx ↦ by rw [← hv x hx]; exact mem_of_allOf h (a := (x.1, v x.2)) (List.mem_map.mpr ⟨x, hx, rfl⟩)

end

theorem allOf_app {α : Type} {P : α → Prop} {l l' : List α} (h : AllOf P (l ++ l')) : AllOf P l ∧ AllOf P l' :=
  ⟨allOf_of_forall fun _ hx ↦ mem_of_allOf h (List.mem_append_left _ hx), allOf_of_forall fun _ hx ↦ mem_of_allOf h (List.mem_append_right _ hx)⟩

theorem lane_written : ∀ h < 2, ∀ (k : Fin 3) (j : Fin 4), (2, 96 * h + (32 * k.val + 8 * j.val), joinS (.var (30 + (3 * (4 * h + j.val) + k.val)))) ∈ SpC.laneW := by decide

theorem test32 (v : BitVec 64) : CmpOp.eq.apply .W32 (BinOp.apply .and .W32 v v) (BitVec.ofNat 64 0) = decide (v.setWidth 32 = 0) := by
  show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 v &&& BitVec.setWidth 32 v)) == BitVec.setWidth 32 (BitVec.ofNat 64 0)) = _
  rw [BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact Iff.rfl

theorem test64 (v : BitVec 64) : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 v v) (BitVec.ofNat 64 0) = decide (v = 0) := by
  show (BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 64 v &&& BitVec.setWidth 64 v)) == BitVec.setWidth 64 (BitVec.ofNat 64 0)) = _
  simp only [BitVec.and_self, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact Iff.rfl

theorem align_lane {p : BitVec 64} {i : Nat} (h : p.toNat % 64 = 0) : BinOp.apply .and .W64 (off p (192 * i) + BitVec.ofInt 64 0) (BitVec.ofNat 64 31) = 0 := by
  rw [Lin.and_apply, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, off, BitVec.toNat_add, BitVec.toNat_ofNat]
  show _ = 0
  omega

section
variable [Host] {rt : Runtime} {S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {C : SpC} {a n b1 : BitVec 64} {b : Nat} {lo : Array E} {e : Buf}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

omit [Host] in
theorem lane_var [Kraken.Labels] {vs : List (BitVec 64)} (hv : vs.length = 7) {r1 r2 x1 x2 : BitVec 64} {i w : Nat} (hw : w < 24) :
    ghosts m0 (vs ++ rest r1 r2 x1 x2 lo i) (30 + w) = limbWord (lo.getD (8 * i + w / 3) 0) ⟨w % 3, Nat.mod_lt _ (by decide)⟩ := by
  unfold ghosts rest
  rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, List.getElem?_map]
  rw [List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  have e : 30 + w - 18 - vs.length - 5 = w := by omega
  congr 1 <;> simp only [e]

/-- **The registers of a cut**, as its template has them. -/
theorem regs_in {A : Cut2} {l : Held} {m : MachineData} {b1 q : BitVec 64} {s : Nat} {r : List (BitVec 64)} (h : HR (vals a n b b1 s q) l m) (hl : ∀ x ∈ l, 18 ≤ x.2 ∧ x.2 < 25) :
    ∀ p ∈ SpC.regs l, reg m p.1 = p.2.eval (A.envAt k (ghosts m0 (vals a n b b1 s q ++ r)) m) := fun p hp ↦ by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact (h x hx).trans (val_below (hl x hx).1 (hl x hx).2).symm

/-- **The words of a cut**, as its template has them. -/
theorem words_in (H : Home') {A : Cut2} {l : HeldW} {m : MachineData} {b1 q : BitVec 64} {s : Nat} {r : List (BitVec 64)} {rs : List (BitVec 64 × Nat)} (hrs : A.regions (ghosts m0 (vals a n b b1 s q ++ r)) = frameReg m0 :: rs)
    (h : HW m0 (vals a n b b1 s q) l m) (hl : ∀ x ∈ l, 18 ≤ x.2 ∧ x.2 < 25) :
    ∀ w ∈ SpC.words l, ByteWord m.dmem ((A.envAt k (ghosts m0 (vals a n b b1 s q ++ r)) m).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (ghosts m0 (vals a n b b1 s q ++ r)) m)) := fun w hw ↦ by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  refine frame_in (k := k) (st := ⟨m, 0⟩) H hrs (show ByteWord m.dmem (gf m0 x.1) 8 (ghosts m0 _ x.2) from ?_)
  rw [val_below (hl x hx).1 (hl x hx).2]
  exact .of (h x hx) rfl

/-- **One turn of the copy**: eight factors more. -/
theorem lane_turn (hC : C.Ok) (H : Home') (hps : PsIn rw ps t) (hp : Placed productsCode k) (he : EightOk e lo.size) (hcap : e.cap < 2 ^ 57) {i : Nat} (hi : i < e.cap) (P : Path' C.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data)
    (m1 : (b1, 24 * lo.size) ∈ l1 ++ pv.block 1 ++ l2) (m2 : (e.ptr, 192 * e.cap) ∈ l1 ++ l2) (hh : (e.ptr, 192 * e.cap) ∉ hold) (hne : (b1, 24 * lo.size) ≠ (e.ptr, 192 * e.cap))
    (hR : HR (vals a n b b1 lo.size e.ptr) C.headR st.data) (low : EsAt st.data.dmem b1 lo.toList) (lanes : ∀ u < i, X8At st.data.dmem (off e.ptr (192 * u)) fun q ↦ lo.getD (8 * u + q) 0)
    (hax : reg st.data .rax = BitVec.ofNat 64 (192 * i + 160)) (hcx : reg st.data .rcx = BitVec.ofNat 64 (e.cap - i)) (hpc : st.pc = Host.addrOf (k + C.head)) (hs : Reaches s0 st)
    (cont : ∀ st', Path' C.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → (∀ q, ¬ scratchRet m0 S q → ¬ InRange e.ptr (192 * e.cap) q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      EsAt st'.data.dmem b1 lo.toList → (∀ u < i + 1, X8At st'.data.dmem (off e.ptr (192 * u)) fun q ↦ lo.getD (8 * u + q) 0) → (i + 1 = e.cap → st'.pc = Host.addrOf (k + C.hi) ∧ HR (vals a n b b1 lo.size e.ptr) C.highR st'.data) →
      (i + 1 < e.cap → st'.pc = Host.addrOf (k + C.head) ∧ HR (vals a n b b1 lo.size e.ptr) C.headR st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (192 * (i + 1) + 160) ∧ reg st'.data .rcx = BitVec.ofNat 64 (e.cap - (i + 1))) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hw := he.wrap
  have hcs := he.cap
  have mid : (e.ptr, 192 * e.cap) ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp m2).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have hok := hC.regs
  simp only [Bool.and_eq_true] at hok
  have bR : ∀ {l : Held}, (l.all fun x ↦ Nat.ble 18 x.2 && Nat.blt x.2 25) = true → ∀ x ∈ l, 18 ≤ x.2 ∧ x.2 < 25 := fun h x hx ↦ by
    have := List.all_eq_true.mp h x hx
    simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using this
  have b1R := bR hok.1.2
  have b2R := bR hok.2
  have s1 : Seen S m0 st.data.dmem (off b1 (192 * i), 192) := (own_seen H P.kept m1).part (by simp only; omega) (by decide)
  have s2 : Seen S m0 st.data.dmem (off e.ptr (192 * i), 192) := (own_seen H P.kept mid).part (by simp only; omega) (by decide)
  have sub : ∀ {p : BitVec 64} {z : Nat}, 192 * i + 192 ≤ z → ∀ q, InRange (off p (192 * i)) 192 q → InRange p z q := fun {p z} hz q hq ↦ by
    have h1 : (q - off p (192 * i)).toNat < 192 := hq
    have e : q = p + BitVec.ofNat 64 (192 * i + (q - off p (192 * i)).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  let vs := vals a n b b1 lo.size e.ptr ++ rest (BitVec.ofNat 64 (192 * i + 160)) (BitVec.ofNat 64 (e.cap - i)) (off b1 (192 * i)) (off e.ptr (192 * i)) lo i
  have hrs : C.lanes.regions (ghosts m0 vs) = frameReg m0 :: [(off b1 (192 * i), 192), (off e.ptr (192 * i), 192)] := rfl
  have hseen : ∀ r ∈ [(off b1 (192 * i), 192), (off e.ptr (192 * i), 192)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [s1, s2]
  have hpw : [(off b1 (192 * i), 192), (off e.ptr (192 * i), 192)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    List.pairwise_pair.mpr (Fragment.apart_of_disjoint s1.pos s2.pos s1.noWrap s2.noWrap fun q hq hq' ↦ hne (own_eq P.kept m1 mid (sub (by omega) q hq) (sub (by omega) q hq')))
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 (e.cap - i)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (e.cap - (i + 1)) := by
    rw [sub_apply]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have ev : ∀ x ∈ C.headR, (Sym.var x.2).eval (C.lanes.envAt k (ghosts m0 vs) st.data) = (vals a n b b1 lo.size e.ptr).getD (x.2 - 18) 0 := fun x hx ↦ val_below (b1R x hx).1 (b1R x hx).2
  have ev' : ∀ x ∈ C.highR, (Sym.var x.2).eval (C.lanes.envAt k (ghosts m0 vs) st.data) = (vals a n b b1 lo.size e.ptr).getD (x.2 - 18) 0 := fun x hx ↦ val_below (b2R x hx).1 (b2R x hx).2
  -- What both ends have.
  have fin : ∀ (st1 : MachineState), (∀ q, ¬ scratchRet m0 S q → ¬ InRange e.ptr (192 * e.cap) q → st1.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, ¬ scratchRet m0 S q → ¬ (((off e.ptr (192 * i)).toNat + 0 ≤ q.toNat) ∧ q.toNat < (off e.ptr (192 * i)).toNat + 192) → st1.data.dmem.get? q = st.data.dmem.get? q) →
      AllOf (fun x ↦ ∀ b n, (C.lanes.regions (ghosts m0 vs))[x.1]? = some (b, n) → WordAt st1.data.dmem (b + BitVec.ofNat 64 x.2.1) 8 (x.2.2.eval (C.lanes.envAt k (ghosts m0 vs) st.data)).toNat) SpC.laneW →
      EsAt st1.data.dmem b1 lo.toList ∧ ∀ u < i + 1, X8At st1.data.dmem (off e.ptr (192 * u)) fun q ↦ lo.getD (8 * u + q) 0 := fun st1 q1 q2 hw1 ↦ by
    refine ⟨Ag.es low fun t ht ↦ q1 _ (P.kept.own_stk H m1 (inRange_lt' (by rwa [Array.length_toList] at ht))) fun hx ↦ hne (own_eq P.kept m1 mid (inRange_lt' (by rwa [Array.length_toList] at ht)) hx), fun u hu ↦ ?_⟩
    by_cases hui : u = i
    · subst hui
      refine x8_of_words fun h hh k' j ↦ ?_
      have := mem_of_allOf hw1 (lane_written h hh k' j) _ _ rfl
      rw [joinS_eval] at this
      have h3 := lane_var (m0 := m0) (lo := lo) (vs := vals a n b b1 lo.size e.ptr) rfl (r1 := BitVec.ofNat 64 (192 * u + 160)) (r2 := BitVec.ofNat 64 (e.cap - u)) (x1 := off b1 (192 * u)) (x2 := off e.ptr (192 * u)) (i := u)
        (w := 3 * (4 * h + j.val) + k'.val) (by omega)
      have e1 : (3 * (4 * h + j.val) + k'.val) / 3 = 4 * h + j.val := by omega
      have e2 : (3 * (4 * h + j.val) + k'.val) % 3 = k'.val := by omega
      simp only [e1, e2] at h3
      have h4 : (Sym.var (30 + (3 * (4 * h + j.val) + k'.val))).eval (C.lanes.envAt k (ghosts m0 vs) st.data) = limbWord (lo.getD (8 * u + (4 * h + j.val)) 0) k' := h3
      rw [h4] at this
      exact this
    · refine x8_keep (lanes u (by omega)) fun t ht ↦ q2 _ (P.kept.own_stk H mid ?_) fun hx ↦ ?_
      · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_lt' (by simp only; omega)
      · unfold NoWrap at hw
        have a1 : (off e.ptr (192 * i)).toNat = e.ptr.toNat + 192 * i := toNat_add_ofNat _ _ (by omega)
        rw [a1, off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx
        omega
  have q2of : ∀ {w : Want} {st1 : MachineState}, Got rt S σ T pool wp tb cell sc blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) C.lanes (ghosts m0 vs) k st.data w st1 → w.dead = false → w.wrR = [(2, 0, 192)] →
      ∀ q, ¬ scratchRet m0 S q → ¬ (((off e.ptr (192 * i)).toNat + 0 ≤ q.toNat) ∧ q.toNat < (off e.ptr (192 * i)).toNat + 192) → st1.data.dmem.get? q = st.data.dmem.get? q := fun G hd hwr q hq hx ↦
    (G.live hd).2.2.1 q hq fun p hp' b' n' hb' ↦ by
      rw [hwr, List.mem_singleton] at hp'
      subst hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs ▸ hb'))
      exact hx
  refine P.want H hps hp (c := (e.ptr, 192 * e.cap)) hC.lanes.1 hC.lanes.2 hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) (.inr ⟨m2, hh⟩)
    (fun w hw' p hp' b' n' hb' q hq ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · rcases List.mem_append.mp hp' with hp' | hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hax, hcx]
    · exact regs_in hR b1R p hp'
  · obtain ⟨w', hw1, rfl⟩ := List.mem_map.mp hw'
    have hw1 := List.mem_range.mp hw1
    have h2 : 8 * i + w' / 3 < lo.size := by omega
    show ByteWord st.data.dmem ((C.lanes.envAt k _ st.data).base 1 + BitVec.ofNat 64 (8 * w')) 8 (ghosts m0 _ (30 + w'))
    rw [lane_var rfl hw1, base_at (i := 0) hrs rfl]
    have h3 := limb_word (es_one low (i := 8 * i + w' / 3) (by rwa [Array.length_toList])) ⟨w' % 3, Nat.mod_lt _ (by decide)⟩
    have e1 : off (off b1 (24 * (8 * i + w' / 3))) (8 * (w' % 3)) = off b1 (192 * i) + BitVec.ofNat 64 (8 * w') := by
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    simp only [e1, Array.getElem_toList] at h3
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
  · simp only [SpC.lanes, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have key : ∀ q : BitVec 64, BinOp.apply .add .W64 q (BitVec.ofNat 64 (192 * i + 160)) = off q (192 * i) + BitVec.ofInt 64 160 := fun q ↦ by
      rw [Lin.add_apply, off, BitVec.add_assoc, show BitVec.ofInt 64 160 = BitVec.ofNat 64 160 by decide, ← BitVec.ofNat_add]
    rcases hp' with rfl | rfl
    · exact (key b1).trans (congrArg (· + _) (base_at (i := 0) hrs rfl).symm)
    · exact (key e.ptr).trans (congrArg (· + _) (base_at (i := 1) hrs rfl).symm)
  · rw [List.mem_singleton.mp hp']
    show (BinOp.apply .and .W64 ((C.lanes.envAt k _ st.data).base 2 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [base_at (i := 1) hrs rfl, align_lane he.aligned]
    decide
  · have : p = (2, 0, 192) := by
      simp only [SpC.wLanes, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> exact List.mem_singleton.mp hp'
    subst this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs ▸ hb'))
    exact sub (by omega) q hq
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, w1⟩ := G.live rfl
    obtain ⟨a1, a2⟩ := fin st1 (fun q h1 h2 ↦ q1 q h1 fun _ ↦ h2) (q2of G rfl rfl) w1
    have e1 : (!CmpOp.eq.apply .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (e.cap - i)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true := G.conds.1
    rw [hsub] at e1
    have e2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (e.cap - (i + 1))) (BitVec.ofNat 64 0) = false := by simpa using e1
    have := of_decide_eq_false (cmp_eq (by omega) (by decide) e2).symm
    refine cont st1 P1 f1 (fun q h1 h2 ↦ q1 q h1 fun _ ↦ h2) a1 a2 (fun h ↦ by omega) (fun _ ↦ ⟨G.stop _ rfl, regs_out (allOf_app r1).2 ev, ?_, (r1.2.1).trans hsub⟩) hs1
    refine r1.1.trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (BitVec.ofNat 64 (192 * i + 160)) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add, show 192 + (192 * i + 160) = 192 * (i + 1) + 160 by omega]
  · obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, w1⟩ := G.live rfl
    obtain ⟨a1, a2⟩ := fin st1 (fun q h1 h2 ↦ q1 q h1 fun _ ↦ h2) (q2of G rfl rfl) w1
    have e1 : (!CmpOp.eq.apply .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (e.cap - i)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false := G.conds.1
    rw [hsub] at e1
    have e2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (e.cap - (i + 1))) (BitVec.ofNat 64 0) = true := by simpa using e1
    have := of_decide_eq_true (cmp_eq (by omega) (by decide) e2).symm
    exact cont st1 P1 f1 (fun q h1 h2 ↦ q1 q h1 fun _ ↦ h2) a1 a2 (fun _ ↦ ⟨G.stop _ rfl, regs_out (allOf_app r1).2 ev'⟩) (fun h ↦ by omega) hs1

/-- **The copy of the low factors**, from its head with `i` groups done. -/
theorem lanes_run (hC : C.Ok) (H : Home') (hps : PsIn rw ps t) (hp : Placed productsCode k) (he : EightOk e lo.size) (hcap : e.cap < 2 ^ 57) (m1 : (b1, 24 * lo.size) ∈ l1 ++ pv.block 1 ++ l2) (m2 : (e.ptr, 192 * e.cap) ∈ l1 ++ l2)
    (hh : (e.ptr, 192 * e.cap) ∉ hold) (hne : (b1, 24 * lo.size) ≠ (e.ptr, 192 * e.cap)) :
    ∀ (d i : Nat) (st : MachineState), i + (d + 1) = e.cap → Path' C.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data → HR (vals a n b b1 lo.size e.ptr) C.headR st.data → EsAt st.data.dmem b1 lo.toList →
      (∀ u < i, X8At st.data.dmem (off e.ptr (192 * u)) fun q ↦ lo.getD (8 * u + q) 0) → reg st.data .rax = BitVec.ofNat 64 (192 * i + 160) → reg st.data .rcx = BitVec.ofNat 64 (e.cap - i) → st.pc = Host.addrOf (k + C.head) → Reaches s0 st →
      (∀ st', Path' C.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → (∀ q, ¬ scratchRet m0 S q → ¬ InRange e.ptr (192 * e.cap) q → st'.data.dmem.get? q = st.data.dmem.get? q) →
        EsAt st'.data.dmem b1 lo.toList → (∀ u < e.cap, X8At st'.data.dmem (off e.ptr (192 * u)) fun q ↦ lo.getD (8 * u + q) 0) → st'.pc = Host.addrOf (k + C.hi) → HR (vals a n b b1 lo.size e.ptr) C.highR st'.data → Reaches s0 st' →
        Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st
  | 0, i, st, hd, P, hR, low, lanes, hax, hcx, hpc, hs, cont => lane_turn hC H hps hp he hcap (by omega) P m1 m2 hh hne hR low lanes hax hcx hpc hs fun st' P' f' q' l' x' h1 _ hs' ↦
    cont st' P' f' q' l' (by rw [← hd]; exact x') (h1 (by omega)).1 (h1 (by omega)).2 hs'
  | d + 1, i, st, hd, P, hR, low, lanes, hax, hcx, hpc, hs, cont => lane_turn hC H hps hp he hcap (by omega) P m1 m2 hh hne hR low lanes hax hcx hpc hs fun st' P' f' q' l' x' _ h1 hs' ↦ by
    obtain ⟨g1, g2, g3, g4⟩ := h1 (by omega)
    exact lanes_run hC H hps hp he hcap m1 m2 hh hne d (i + 1) st' (by omega) P' g2 l' x' g3 g4 g1 hs' fun st2 P2 f2 q2 ↦ cont st2 P2 (f'.trans f2) fun q h1 h2 ↦ (q2 q h1 h2).trans (q' q h1 h2)

omit [Host] in
theorem bounds_all {l : Held} {k : Nat} (h : (l.all fun x ↦ Nat.ble 18 x.2 && Nat.blt x.2 k) = true) : ∀ x ∈ l, 18 ≤ x.2 ∧ x.2 < k := fun x hx ↦ by
  have := List.all_eq_true.mp h x hx
  simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using this

variable {zs ws : List E} {p : BitVec 64} {bb : BitVec 64 × Nat}

/-- **From the end of the copy to the return of the second `eq_table`.** -/
theorem high_run (hC : C.Ok) (H : Home') (hps : PsIn rw ps t) (hp : Placed productsCode k) (Q : EqEntry S σ T pool wp tb cell sc blocks rw m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc) (hS : eqStack Sc + 3184 ≤ S)
    (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (hwl : ws.length < 59) (he : EightOk e (2 ^ zs.length)) (hb1 : b1 ≠ 0 ∧ b1.toNat % 8 = 0)
    (P : Path' C.wr hold h0 lines (depth m0) l1 (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2) σ' pv sp bytes st.data) (hes : EsAt st.data.dmem p (zs ++ ws))
    (hbb : zs.length + ws.length ≠ 0 → bb ∈ hold ∧ ∀ q, InRange p (24 * (zs.length + ws.length)) q → InRange bb.1 bb.2 q)
    (hA : ∀ env : Env, env.vars 18 = a → env.vars 20 = BitVec.ofNat 64 zs.length → C.hiA.eval env = off p (24 * zs.length)) (hN : ∀ env : Env, env.vars 19 = n → env.vars 20 = BitVec.ofNat 64 zs.length → C.hiN.eval env = BitVec.ofNat 64 ws.length)
    (hR : HR (vals a n zs.length b1 (2 ^ zs.length) e.ptr) C.highR st.data) (hW : HW m0 (vals a n zs.length b1 (2 ^ zs.length) e.ptr) C.midW st.data) (low : EsAt st.data.dmem b1 (eqTable zs).toList)
    (lanes : ∀ u < e.cap, X8At st.data.dmem (off e.ptr (192 * u)) fun q ↦ (eqTable zs).getD (8 * u + q) 0) (hpc : st.pc = Host.addrOf (k + C.hi)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' lines'' b2, st'.pc = Host.addrOf (k + C.i2) → Path' C.wr hold h0 lines'' (depth m0) l1 ((b2, 24 * 2 ^ ws.length) :: (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2)) σ'' pv sp bytes st'.data →
      SplitMem st'.data.dmem zs ws b1 b2 e → HR (vals a n zs.length b1 (2 ^ zs.length) e.ptr) C.lastR st'.data → HW m0 (vals a n zs.length b1 (2 ^ zs.length) e.ptr) C.lastW st'.data → FW m0 st'.data 672 (2 ^ ws.length) →
      FW m0 st'.data 680 b2.toNat → FW m0 st'.data 688 (2 ^ ws.length) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hok := hC.regs
  have hkw := hC.words
  simp only [Bool.and_eq_true] at hok hkw
  have bR := bounds_all hok.2
  have bL := fun x hx ↦ below_at (l := C.lastR) hok.1.1.2 (x := x) hx
  have bW := fun x hx ↦ belowW_at (w := C.midW) hkw.1.2 (x := x) hx
  have bE := fun x hx ↦ belowW_at (w := C.lastW) hkw.2 (x := x) hx
  have hl : ∀ {r : List E}, (eqTable r).size = 2 ^ r.length := ProverAsm.Model.Gkr.size_eqTable _
  have mb1 : (b1, 24 * 2 ^ zs.length) ∈ l1 ++ pv.block 1 ++ (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2) := List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have me : e.cap ≠ 0 → (e.ptr, 192 * e.cap) ∈ l1 ++ pv.block 1 ++ (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2) := fun h ↦
    List.mem_append_right _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right h]; exact List.mem_singleton_self _))
  let vs := vals a n zs.length b1 (2 ^ zs.length) e.ptr ++ rest 0 0 0 0 #[] 0
  have hrs : C.high.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P.want H hps hp (c := (0, 0)) hC.high.1 hC.high.2 hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (words_in H hrs hW fun x hx ↦ ⟨(bW x hx).1, Nat.lt_succ_of_lt (bW x hx).2.1⟩) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs ⟨fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact regs_in hR bR p hp'
  obtain ⟨P1, q1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
  have hR1 : HR (vals a n zs.length b1 (2 ^ zs.length) e.ptr) C.lastR st1.data := regs_out (allOf_app r1).2 fun x hx ↦ val_below (bL x hx).1 (bL x hx).2.1
  have same : ∀ {b : BitVec 64 × Nat}, b ∈ l1 ++ pv.block 1 ++ (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2) → ∀ q, InRange b.1 b.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun hb q hq ↦ q1 q (P.kept.own_stk H hb hq) fun h ↦ (h rfl).elim
  have hes1 : EsAt st1.data.dmem p (zs ++ ws) := Ag.es hes fun i hi ↦ by
    rw [List.length_append] at hi
    obtain ⟨h1, h2⟩ := hbb (by omega)
    exact same (P.mem h1) _ (h2 _ (inRange_lt' hi))
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  have hsi : reg st1.data .rsi = off p (24 * zs.length) := r1.2.1.trans (hA _ rfl rfl)
  refine P1.eq_table H hps Q hspec hSc hS hop g1 (r1.1.trans (frame_ptr H hrs 672)) (by decide) (r := ws) (r1.2.2.1.trans (hN _ rfl rfl)) hwl (by rw [hsi]; exact es_part (ws := []) hes1 (by rw [List.append_nil])) (b := bb) (fun h ↦ ?_) hC.wr.2.1 hs1 stop
    fun st2 σ2 lines2 b2 P2 ha w0 w1 w2 hv hb0 hb8 ↦ ?_
  · obtain ⟨h1, h2⟩ := hbb (by omega)
    refine ⟨P.mem h1, fun q hq ↦ h2 q ?_⟩
    rw [hsi] at hq
    have h3 : (q - off p (24 * zs.length)).toNat < 24 * ws.length := hq
    have e : q = p + BitVec.ofNat 64 (24 * zs.length + (q - off p (24 * zs.length)).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  have keep : ∀ {b : BitVec 64 × Nat}, b ∈ l1 ++ pv.block 1 ++ (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2) → ∀ q, InRange b.1 b.2 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun hb q hq ↦ (ha.blocks _ hb q hq).trans (same hb q hq)
  refine cont st2 σ2 lines2 b2 (ha.pc.trans g2) P2 ⟨he, Ag.es low fun i hi ↦ ?_, hv, fun u hu ↦ x8_keep (lanes u hu) fun i hi ↦ ?_, hb1, ⟨hb0, hb8⟩⟩ (fun x hx ↦ (ha.regs x.1 (bL x hx).2.2).trans (hR1 x hx))
    (((show HW m0 _ C.lastW st.data from fun x hx ↦ hW x (hC.last hx)).keep (L := [(672, 696)]) ((FrSame.into (fun _ _ _ ↦ rfl) f1 rfl).into ha.frame rfl)) fun x hx ↦ (bE x hx).2.2) w0 w1 w2 ha.reach
  · rw [Array.length_toList, hl] at hi
    exact keep mb1 _ (inRange_lt' hi)
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep (me (by omega)) _ (inRange_lt' (by simp only; omega))

/-- **The answer of `posix_memalign`**, `q0` at 672: an error or no block, or the head of the copy. -/
theorem given_run (hC : C.Ok) (H : Home') (hps : PsIn rw ps t) (hp : Placed productsCode k) {s : Nat} {q0 : BitVec 64} (P : Path' C.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hR : HR (vals a n b b1 s q0) C.givenR st.data)
    (hW : HW m0 (vals a n b b1 s q0) C.midW st.data) (hq : FW m0 st.data 672 q0.toNat) (hpc : st.pc = Host.addrOf (k + C.ip)) (hs : Reaches s0 st)
    (why : (reg st.data .rax).setWidth 32 ≠ 0 ∨ q0 = 0 → Host.refuses) (bad : (reg st.data .rax).setWidth 32 ≠ 0 ∨ q0 = 0 → ∀ st', Reaches st st' → RefusedExit st' → Eventually (step1 Host.exe) R st')
    (good : (reg st.data .rax).setWidth 32 = 0 → ∀ st', st'.pc = Host.addrOf (k + C.head) → Path' C.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) → HR (vals a n b b1 s q0) C.headR st'.data → reg st'.data .rax = BitVec.ofNat 64 160 → reg st'.data .rcx = BitVec.ofNat 64 (s / 8) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hok := hC.regs
  have hkw := hC.words
  simp only [Bool.and_eq_true] at hok hkw
  have bR := fun x hx ↦ below_at (l := C.givenR) hok.1.1.1.2 (x := x) hx
  have bH := bounds_all hok.1.2
  have bW := fun x hx ↦ belowW_at (w := C.midW) hkw.1.2 (x := x) hx
  let vs := vals a n b b1 s q0 ++ rest (reg st.data .rax) 0 0 0 #[] 0
  have hrs : C.given.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have t32 := test32 (reg st.data .rax)
  have t64 := test64 q0
  have exit : ∀ {st1 : MachineState} {w : Want}, Got rt S σ T pool wp tb cell sc blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) C.given (ghosts m0 vs) k st.data w st1 → w.dead = false → w.stop = some (.call SpC.errL C.ie) → (Reg64.rdi, Sym.lit 64) ∈ w.regs →
      Host.refuses → RefusedExit st1 := fun G hd h1 h2 href ↦ .inl ⟨(G.stop _ h1).1, by
    obtain ⟨-, -, -, r1, -⟩ := G.live hd
    rw [mem_of_allOf r1 h2]
    show BitVec.ofNat 64 64 ≠ 0
    decide, href⟩
  refine P.want H hps hp (c := (0, 0)) hC.given.1 hC.given.2 hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl)
    (fun w hw p hp' ↦ ?_) (Reaches.refl st) ⟨fun st1 G hs1 _ ↦ have h : (reg st.data .rax).setWidth 32 ≠ 0 := ?_; bad (.inl h) st1 hs1 (exit G rfl rfl (.head _) (why (.inl h))), fun st1 G hs1 _ ↦ have h : q0 = 0 := ?_; bad (.inr h) st1 hs1 (exit G rfl rfl (.head _) (why (.inr h))), fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    rcases List.mem_cons.mp hp' with rfl | hp'
    · rfl
    · exact regs_in hR (fun x hx ↦ ⟨(bR x hx).1, Nat.lt_succ_of_lt (bR x hx).2.1⟩) p hp'
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_in H hrs (ByteWord.of hq rfl)
    · exact words_in H hrs hW (fun x hx ↦ ⟨(bW x hx).1, Nat.lt_succ_of_lt (bW x hx).2.1⟩) w hw'
  · simp only [SpC.wGiven, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hp'
  · have e2 : (!CmpOp.eq.apply .W32 (BinOp.apply .and .W32 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0)) = true := G.conds.1
    rw [t32] at e2
    simpa using e2
  · have e2 : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 q0 q0) (BitVec.ofNat 64 0) = true := G.conds.1
    rw [t64] at e2
    exact of_decide_eq_true e2
  · have e2 : (!CmpOp.eq.apply .W32 (BinOp.apply .and .W32 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0)) = false := G.conds.1
    rw [t32] at e2
    obtain ⟨P1, q1⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, -, -⟩ := G.live rfl
    exact good (by simpa using e2) st1 (G.stop _ rfl) P1 f1 (fun q hq ↦ q1 q hq fun h ↦ (h rfl).elim) (regs_out (allOf_app r1).2 fun x hx ↦ val_below (bH x hx).1 (bH x hx).2) r1.1 r1.2.1 (hs.trans hs1)

set_option maxHeartbeats 1000000 in
/-- **`SplitEq::new`** of the coordinates `zs ++ ws` at the address in RSI, in the held block `bb`: from the first call of `eq_table` to the return of the second, or to a refused allocation. -/
public theorem split_run (hC : C.Ok) (H : Home') (hps : PsIn rw ps t) (hp : Placed productsCode k) (Q : EqEntry S σ T pool wp tb cell sc blocks rw m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc) (hS : eqStack Sc + 3184 ≤ S)
    (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (hzl : zs.length < 59) (hwl : ws.length < 59)
    (P : Path' C.wr (l1 ++ l2) st.data lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hes : EsAt st.data.dmem (reg st.data .rsi) (zs ++ ws))
    (hbb : zs.length + ws.length ≠ 0 → bb ∈ l1 ++ l2 ∧ ∀ q, InRange (reg st.data .rsi) (24 * (zs.length + ws.length)) q → InRange bb.1 bb.2 q)
    (hA : ∀ env : Env, env.vars 18 = a → env.vars 20 = BitVec.ofNat 64 zs.length → C.hiA.eval env = off (reg st.data .rsi) (24 * zs.length))
    (hN : ∀ env : Env, env.vars 19 = n → env.vars 20 = BitVec.ofNat 64 zs.length → C.hiN.eval env = BitVec.ofNat 64 ws.length) (hR : HR (vals a n zs.length 0 0 0) C.lowR st.data) (hW : HW m0 (vals a n zs.length 0 0 0) C.preW st.data)
    (hpc : st.pc = Kraken.label! eqTableLabel) (hret : retOf st.data = Host.addrOf (k + C.i1)) (hdi : reg st.data .rdi = gf m0 1472) (hdx : reg st.data .rdx = BitVec.ofNat 64 zs.length) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' lines'' b1 b2 e, st'.pc = Host.addrOf (k + C.i2) → Path' C.wr (l1 ++ l2) st.data lines'' (depth m0) l1 ((b2, 24 * 2 ^ ws.length) :: (e.block 192 ++ (b1, 24 * 2 ^ zs.length) :: l2)) σ'' pv sp bytes st'.data →
      SplitMem st'.data.dmem zs ws b1 b2 e → HR (vals a n zs.length b1 (2 ^ zs.length) e.ptr) C.lastR st'.data → HW m0 (vals a n zs.length b1 (2 ^ zs.length) e.ptr) C.lastW st'.data → FW m0 st'.data 672 (2 ^ ws.length) →
      FW m0 st'.data 680 b2.toNat → FW m0 st'.data 688 (2 ^ ws.length) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hok := hC.regs
  have hkw := hC.words
  simp only [Bool.and_eq_true] at hok hkw
  have bR := fun x hx ↦ below_at (l := C.lowR) hok.1.1.1.1 (x := x) hx
  have bG := fun x hx ↦ below_at (l := C.givenR) hok.1.1.1.2 (x := x) hx
  have bH := bounds_all hok.2
  have bP := fun x hx ↦ belowW_at (w := C.preW) hkw.1.1 (x := x) hx
  have bW := fun x hx ↦ belowW_at (w := C.midW) hkw.1.2 (x := x) hx
  have hl : ∀ {r : List E}, (eqTable r).size = 2 ^ r.length := ProverAsm.Model.Gkr.size_eqTable _
  have hp1 : 2 ^ zs.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hes0 : EsAt st.data.dmem (reg st.data .rsi) zs := by
    have := es_part (ys := []) hes rfl
    rwa [off, show BitVec.ofNat 64 (24 * ([] : List E).length) = 0#64 from rfl, BitVec.add_zero] at this
  refine P.eq_table H hps Q hspec hSc hS hop hpc hdi (by decide) hdx hzl hes0 (b := bb) (fun h ↦ ?_) hC.wr.2.2 hs stop fun st1 σ1 lines1 b1 P1 ha w0 w1 w2 hv hb0 hb8 ↦ ?_
  · obtain ⟨h1, h2⟩ := hbb (by omega)
    exact ⟨P.mem h1, fun q hq ↦ h2 q (Nat.lt_of_lt_of_le hq (by omega))⟩
  generalize hlo : eqTable zs = lo at hv
  have hsz : lo.size = 2 ^ zs.length := by rw [← hlo, hl]
  -- The coordinates stay.
  have coords : ∀ {m : MachineData}, OwnSame (l1 ++ l2) st.data.dmem m.dmem → EsAt m.dmem (reg st.data .rsi) (zs ++ ws) := fun ho ↦ Ag.es hes fun i hi ↦ by
    rw [List.length_append] at hi
    obtain ⟨h1, h2⟩ := hbb (by omega)
    exact ho _ h1 _ (h2 _ (inRange_lt' hi))
  -- After the first table.
  have hR1 : HR (vals a n zs.length b1 (2 ^ zs.length) 0) C.lowR st1.data := fun x hx ↦ ((ha.regs x.1 (bR x hx).2.2).trans (hR x hx)).trans (val_first (bR x hx).2.1)
  have hW1 : HW m0 (vals a n zs.length b1 (2 ^ zs.length) 0) C.lowW st1.data := fun x hx ↦ by
    have nat : (BitVec.ofNat 64 (2 ^ zs.length)).toNat = 2 ^ zs.length := by rw [BitVec.toNat_ofNat]; omega
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · show FW m0 st1.data 1472 (BitVec.ofNat 64 (2 ^ zs.length)).toNat; rw [nat]; exact w0
      · exact w1
      · show FW m0 st1.data 1488 (BitVec.ofNat 64 (2 ^ zs.length)).toNat; rw [nat]; exact w2
    · rw [← val_first (q := 0) (b1 := 0) (s := 0) (bP x hx).2.1]
      exact ha.frame.word (bP x hx).2.2.1 (bP x hx).2.2.2 (hW x hx)
  have bLw : ∀ x ∈ C.lowW, 18 ≤ x.2 ∧ x.2 < 25 := fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide) fun h ↦ ⟨(bP x h).1, by have := (bP x h).2.1; omega⟩
  have hsy : "posix_memalign" ∈ runtimeSyms := by decide +kernel
  let vs := vals a n zs.length b1 (2 ^ zs.length) 0 ++ rest 0 0 0 0 #[] 0
  have hrs : C.low.regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "posix_memalign", 8)] := rfl
  have h8 : eightsS.eval (C.low.envAt k (ghosts m0 vs) st1.data) = BitVec.ofNat 64 (2 ^ zs.length / 8) := eightsS_eval rfl (by omega)
  have mb1 : (b1, 24 * 2 ^ zs.length) ∈ l1 ++ pv.block 1 ++ ((b1, 24 * 2 ^ zs.length) :: l2) := List.mem_append_right _ List.mem_cons_self
  refine P1.want H hps hp (c := (0, 0)) hC.low.1 hC.low.2 hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P1.kept hsy) (List.pairwise_singleton _ _) (ha.pc.trans hret) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) ha.reach ⟨fun st2 G hs2 hlv ↦ ?_, fun st2 G hs2 hlv ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact regs_in hR1 (fun x hx ↦ ⟨(bR x hx).1, by have := (bR x hx).2.1; omega⟩) p hp'
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · rw [base_at (i := 0) hrs rfl, BitVec.add_zero]
      exact got_label P1.kept hsy
    · exact words_in H hrs hW1 bLw w hw'
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  · simp only [SpC.wLow, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  · -- Fewer than eight factors: no block.
    have e1 : CmpOp.eq.apply .W64 (eightsS.eval (C.low.envAt k (ghosts m0 vs) st1.data)) (BitVec.ofNat 64 0) = true := G.conds.1
    rw [h8] at e1
    have e0 := of_decide_eq_true (cmp_eq (by omega) (by decide) e1).symm
    obtain ⟨P2, q2⟩ := hlv rfl
    obtain ⟨-, -, -, r2, w3, -⟩ := G.live rfl
    have ev : ∀ i, 18 ≤ i → i < 25 → (SpC.vNone i).eval (C.low.envAt k (ghosts m0 vs) st1.data) = (vals a n zs.length b1 (2 ^ zs.length) 64).getD (i - 18) 0 := fun i h1 h2 ↦ by
      unfold SpC.vNone
      split
      · rename_i h; subst h; exact h8
      split
      · rename_i h; subst h; rfl
      · exact (val_below h1 h2).trans (val_any (by omega))
    have he : EightOk ⟨64, 0⟩ (2 ^ zs.length) := ⟨e0.symm, by decide, by decide, by unfold NoWrap; decide⟩
    have low2 : EsAt st2.data.dmem b1 lo.toList := Ag.es hv fun i hi ↦ by
      rw [Array.length_toList, hsz] at hi
      exact q2 _ (P1.kept.own_stk H mb1 (inRange_lt' hi)) fun h ↦ (h rfl).elim
    refine high_run hC H hps hp Q hspec hSc hS hop hwl (e := ⟨64, 0⟩) he ⟨hb0, hb8⟩ P2 (coords P2.own) (fun h ↦ hbb h) hA hN (regs_out (allOf_app r2).2 fun x hx ↦ ev _ (bH x hx).1 (bH x hx).2)
      (words_out w3 fun x hx ↦ ev _ (bW x hx).1 (Nat.lt_succ_of_lt (bW x hx).2.1)) (by rw [hlo]; exact low2) (fun u hu ↦ absurd hu (Nat.not_lt_zero _)) (G.stop _ rfl) hs2 stop fun st' σ'' lines'' b2 ↦ cont st' σ'' lines'' b1 b2 ⟨64, 0⟩
  -- The block is asked for.
  have e1 : CmpOp.eq.apply .W64 (eightsS.eval (C.low.envAt k (ghosts m0 vs) st1.data)) (BitVec.ofNat 64 0) = false := G.conds.1
  rw [h8] at e1
  have e0 := of_decide_eq_false (cmp_eq (by omega) (by decide) e1).symm
  have hby : bytesS.eval (C.low.envAt k (ghosts m0 vs) st1.data) = BitVec.ofNat 64 (192 * (2 ^ zs.length / 8)) := bytesS_eval rfl (by omega)
  obtain ⟨P2, q2⟩ := hlv rfl
  obtain ⟨-, -, -, r2, w3, -⟩ := G.live rfl
  have ev : ∀ i, 18 ≤ i → i < 24 → ∀ q, (SpC.vCount i).eval (C.low.envAt k (ghosts m0 vs) st1.data) = (vals a n zs.length b1 (2 ^ zs.length) q).getD (i - 18) 0 := fun i h1 h2 q ↦ by
    unfold SpC.vCount
    split
    · rename_i h; subst h; exact h8
    · exact (val_below h1 (by omega)).trans (val_any h2)
  have hR2 : ∀ q, HR (vals a n zs.length b1 (2 ^ zs.length) q) C.givenR st2.data := fun q ↦ regs_out (allOf_app r2).2 fun x hx ↦ ev _ (bG x hx).1 (bG x hx).2.1 q
  have hW2 : ∀ q, HW m0 (vals a n zs.length b1 (2 ^ zs.length) q) C.midW st2.data := fun q ↦ words_out (w := C.midW) (v := SpC.vCount) w3.2 fun x hx ↦ ev _ (bW x hx).1 (bW x hx).2.1 q
  have v672 : FW m0 st2.data 672 (0 : BitVec 64).toNat := w3.1
  have low2 : EsAt st2.data.dmem b1 lo.toList := Ag.es hv fun i hi ↦ by
    rw [Array.length_toList, hsz] at hi
    exact q2 _ (P1.kept.own_stk H mb1 (inRange_lt' hi)) fun h ↦ (h rfl).elim
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  obtain ⟨hcall, hip⟩ := hC.call
  refine P2.memalign H hps hpm hSr hop g1 (o := 672) (i := 6) (n := 192 * (2 ^ zs.length / 8)) (r2.1.trans (frame_ptr H hrs 672)) (by decide) (by rw [r2.2.1]; rfl) (by decide)
    (by rw [r2.2.2.1, hby, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) hC.wr.1 hs2 (fun st3 σ3 hx why P3 h3 ↦ ?_) fun st3 σ3 q0 hx hq64 wq P3 h3 ↦ ?_
  · -- The allocation was refused.
    refine given_run hC H hps hp (q0 := 0) P3 (fun x hx ↦ (h3.regs _ (bG x hx).2.2).trans (hR2 0 x hx)) ((hW2 0).keep h3.frame fun x hx ↦ ⟨rfl, (bW x hx).2.2.2⟩) (h3.frame.word rfl (by decide) v672) (h3.pc.trans g2) h3.reach (fun _ ↦ why) (fun _ st4 s4 he ↦ ?_)
      fun hx' ↦ absurd hx' hx
    have := h3.answered (fun v ↦ v.setWidth 32 ≠ 0) hx st4 s4
    rw [g2] at this
    exact .done _ (stop _ (lib_stop hcall rfl (by rw [Nat.sub_add_cancel hip]; exact this) he))
  · -- The block is there.
    have mq : (q0, 192 * (2 ^ zs.length / 8)) ∈ l1 ++ pv.block 1 ++ ((q0, 192 * (2 ^ zs.length / 8)) :: (b1, 24 * 2 ^ zs.length) :: l2) := List.mem_append_right _ List.mem_cons_self
    have hq0 : q0 ≠ 0 := (own_live P3.kept mq).2.2.1
    have hnd := List.nodup_cons.mp ((List.perm_middle.nodup_iff).mp (own_nodup P3.kept))
    have he : EightOk ⟨q0, 2 ^ zs.length / 8⟩ (2 ^ zs.length) := ⟨rfl, hq0, hq64, (own_live P3.kept mq).2.1⟩
    have hbe : (Buf.mk q0 (2 ^ zs.length / 8)).block 192 = [(q0, 192 * (2 ^ zs.length / 8))] := by rw [Buf.block, ite_eq_right (by simpa using e0)]
    refine given_run hC H hps hp (q0 := q0) P3 (fun x hx ↦ (h3.regs _ (bG x hx).2.2).trans (hR2 q0 x hx)) ((hW2 q0).keep h3.frame fun x hx ↦ (bW x hx).2.2) wq (h3.pc.trans g2) h3.reach (fun hx' ↦ hx'.elim (fun h ↦ absurd hx h) fun h ↦ absurd h hq0) (fun hx' ↦ ?_)
      fun _ st4 p4 P4 f4 q4 hR4 rax rcx s4 ↦ ?_
    · rcases hx' with hx' | hx'
      · exact absurd hx hx'
      · exact absurd hx' hq0
    have mb2 : (b1, 24 * lo.size) ∈ l1 ++ pv.block 1 ++ ((q0, 192 * (2 ^ zs.length / 8)) :: (b1, 24 * 2 ^ zs.length) :: l2) := by rw [hsz]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have he' : EightOk ⟨q0, 2 ^ zs.length / 8⟩ lo.size := by rw [hsz]; exact he
    rw [← hsz] at hR4
    have low4 : EsAt st4.data.dmem b1 lo.toList := Ag.es low2 fun i hi ↦ by
      rw [Array.length_toList, hsz] at hi
      exact (q4 _ (P3.kept.own_stk H mb2 (inRange_lt' (by rwa [hsz])))).trans (h3.blocks _ mb1 _ (inRange_lt' hi))
    refine lanes_run hC H hps hp (e := ⟨q0, 2 ^ zs.length / 8⟩) he' (by show 2 ^ zs.length / 8 < _; omega) mb2 (List.mem_append_right _ List.mem_cons_self) (fun h ↦ hnd.1 ?_) (fun h ↦ hnd.1 ?_) (2 ^ zs.length / 8 - 1) 0 st4
      (by show 0 + _ = 2 ^ zs.length / 8; omega) P4 hR4 low4 (fun u hu ↦ absurd hu (Nat.not_lt_zero _)) rax rcx p4 s4 fun st5 P5 f5 _ low5 lanes5 p5 hR5 s5 ↦ ?_
    · exact (List.mem_append.mp h).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · rw [hsz] at h; rw [← h]; exact List.mem_append_right _ List.mem_cons_self
    rw [hsz] at hR5
    refine high_run hC H hps hp Q hspec hSc hS hop hwl (e := ⟨q0, 2 ^ zs.length / 8⟩) he ⟨hb0, hb8⟩ (by rw [hbe]; exact P5) (coords P5.own) (fun h ↦ hbb h) hA hN hR5
      ((((hW2 q0).keep h3.frame fun x hx ↦ (bW x hx).2.2).keep f4 fun x hx ↦ ⟨rfl, (bW x hx).2.2.2⟩).keep f5 fun x hx ↦ ⟨rfl, (bW x hx).2.2.2⟩) (by rw [hlo]; exact low5) (by rw [hlo]; exact lanes5) p5 s5 stop
      fun st' σ'' lines'' b2 ↦ cont st' σ'' lines'' b1 b2 _

omit [Host] in
/-- **The coordinates in two parts**, as `SplitEq::new` takes them. -/
public theorem coords_split (xs : List E) : ∃ zs ws : List E, xs = zs ++ ws ∧ zs.length = Round.lowOf xs.length ∧ ws.length = xs.length - Round.lowOf xs.length ∧
    ProverAsm.Model.Gkr.SplitEq.new xs = ⟨eqTable zs, eqTable ws, zs.length⟩ := by
  have hb : Round.lowOf xs.length ≤ xs.length := by unfold Round.lowOf; omega
  have hz : (xs.take (Round.lowOf xs.length)).length = Round.lowOf xs.length := by rw [List.length_take]; omega
  refine ⟨xs.take (Round.lowOf xs.length), xs.drop (Round.lowOf xs.length), (List.take_append_drop _ _).symm, hz, List.length_drop, ?_⟩
  rw [hz]
  rfl

/-- **The ten words of a `SplitEq`** at `o`. -/
@[expose] public def splitW (zs ws : List E) (b1 b2 : BitVec 64) (e : Buf) : List (BitVec 64) :=
  [BitVec.ofNat 64 (2 ^ zs.length), b1, BitVec.ofNat 64 (2 ^ zs.length), BitVec.ofNat 64 (2 ^ ws.length), b2, BitVec.ofNat 64 (2 ^ ws.length), BitVec.ofNat 64 e.cap, e.ptr, BitVec.ofNat 64 e.cap, BitVec.ofNat 64 zs.length]

omit [Host] in
/-- **The `SplitEq` from its words and its blocks.** -/
public theorem weights_at {m : MachineData} {b2 : BitVec 64} {o : Nat} (hzl : zs.length < 59) (hwl : ws.length < 59) (h : SplitMem m.dmem zs ws b1 b2 e) (hw : ∀ i < 10, FW m0 m (o + 8 * i) ((splitW zs ws b1 b2 e).getD i 0).toNat) :
    WeightsAt m.dmem (gf m0 o) ⟨⟨b1, 2 ^ zs.length⟩, ⟨b2, 2 ^ ws.length⟩, e⟩ ⟨eqTable zs, eqTable ws, zs.length⟩ := by
  have hl : ∀ {r : List E}, (eqTable r).size = 2 ^ r.length := ProverAsm.Model.Gkr.size_eqTable _
  have hp1 : 2 ^ zs.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ ws.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hcs := h.eight.cap
  have u : ∀ i < 10, UsizeAt m.dmem (off (gf m0 o) (8 * i)) ((splitW zs ws b1 b2 e).getD i 0).toNat := fun i hi ↦ by
    have := hw i hi
    rw [FW, gf_add] at this
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt this (BitVec.isLt _)
  have v : ∀ i < 10, ∀ n < 2 ^ 64, (splitW zs ws b1 b2 e).getD i 0 = BitVec.ofNat 64 n → UsizeAt m.dmem (off (gf m0 o) (8 * i)) n := fun i hi n hn e ↦ by
    have := u i hi
    rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  have u0 : UsizeAt m.dmem (gf m0 o) (2 ^ zs.length) := by have := v 0 (by decide) _ (by omega) rfl; rwa [off, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  have oo : ∀ p n n', off (off p n) n' = off p (n + n') := fun p n n' ↦ by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨⟨u0, u 1 (by decide), by rw [hl]; exact v 2 (by decide) (2 ^ zs.length) (by omega) rfl, by rw [hl], by show 2 ^ zs.length < _; omega, h.ok1.1, h.ok1.2⟩, h.low⟩,
    ⟨⟨v 3 (by decide) (2 ^ ws.length) (by omega) rfl, by rw [oo]; exact u 4 (by decide), by rw [oo, hl]; exact v 5 (by decide) (2 ^ ws.length) (by omega) rfl, by rw [hl], by show 2 ^ ws.length < _; omega, h.ok2.1, h.ok2.2⟩, h.high⟩,
    ⟨⟨v 6 (by decide) e.cap (by omega) rfl, by rw [oo]; exact u 7 (by decide), by rw [oo, hl, ← hcs]; exact v 8 (by decide) e.cap (by omega) rfl, by rw [hl, ← hcs], by show e.cap < _; omega, h.eight.ne, by have := h.eight.aligned; show e.ptr.toNat % 8 = 0; omega⟩, h.eight.aligned,
      by rw [hl, ← hcs]; exact h.eight.wrap, fun u hu ↦ h.lanes u (by rwa [hl, ← hcs] at hu)⟩, v 9 (by decide) zs.length (by omega) rfl⟩

end

end ProverAsm.Bus.X64.Products.Split

#guard_axioms ProverAsm.Bus.X64.Products.Split.split_run
#guard_axioms ProverAsm.Bus.X64.Products.Split.weights_at
