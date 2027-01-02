module

public import ProverAsm.Commit.X64.Rows.CosetFacts
public import ProverX64V3Clmul.Ntt.Transform.ShiftNat
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.CosetCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: from `dedup` to the first record

The assertions of `Rebuild::new` hold by `RebuildOk` (`cY_step`), the first call of `next` gives a coset, and its record is
the first of a block of four (`first_run`).
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Commit.X64.RebuildNext (IsRun NextSpec)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- **The coset that `next` gave**: `r` sub-blocks from the sub-block `i`, its rows at `q`; the ghosts of the item and of the
iterator past it. -/
structure Item (gg : Nat) (subs : List Nat) (i r : Nat) (q : BitVec 64) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  run : IsRun gg (subs.drop i) r
  ne : q ≠ 0
  rows : RowsIn d gg subs [⟨i, r, q⟩]
  g43 : g 43 = off (g 24) (8 * (i + r))
  g44 : g 44 = BitVec.ofNat 64 (subs.length - (i + r))
  g45 : g 45 = BitVec.ofNat 64 (i + r)
  g46 : g 46 = BitVec.ofNat 64 i
  g47 : g 47 = BitVec.ofNat 64 (i + r)
  g48 : g 48 = BitVec.ofNat 64 (subs.getD i 0 / 2 ^ gg)
  g49 : g 49 = BitVec.ofNat 64 r
  g50 : g 50 = q
  g51 : g 51 = BitVec.ofNat 64 r

/-! ## Values -/

/-- The code's test that `num_ntts` is a multiple of 8. -/
theorem n8_ev [Kraken.Labels] {env : Env} {a : Sym} {m : Nat} (ha : a.eval env = BitVec.ofNat 64 m) :
    (SBool.cmp .eq .W8 (.bin .and .W8 a (.lit 7)) (.lit 0)).eval env = decide (m % 8 = 0) := by
  show (low .W8 (BinOp.apply .and .W8 (a.eval env) (BitVec.ofNat 64 7)) == low .W8 (BitVec.ofNat 64 0)) = _
  rw [ha, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  have h7 : ∀ x : Nat, x &&& 7 = x % 8 := fun x => Nat.and_two_pow_sub_one_eq_mod x 3
  simp only [BinOp.apply, low, ext]
  simp [h7]

/-- The shift of a lane, as the code computes it at 32 bits. -/
theorem shift32 {a b : Nat} (ha : a < 64) (hb : b ≤ a) :
    BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 b))
      (BitVec.ofNat 64 63) = BitVec.ofNat 64 (a - b) :=
  (by decide +kernel : ∀ x < 64, ∀ y < 64, y ≤ x →
    BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x)) (BitVec.ofNat 64 y))
      (BitVec.ofNat 64 63) = BitVec.ofNat 64 (x - y)) a ha b (by omega) hb

theorem ule_ev [Host] {env : Env} {a b : Sym} {m n : Nat} (ha : a.eval env = BitVec.ofNat 64 m)
    (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = decide (m ≤ n) := by
  show ((SBool.cmp .ult .W64 a b).eval env || (SBool.cmp .eq .W64 a b).eval env) = _
  rw [ult_ev ha hb hm hn, eq_ev ha hb hm hn, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

section
variable [Host]

/-- After the first call of `next`. -/
def AtNA (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ r q, RebC rt σ0 m0 N start deep maxG nl n ps [(q, 8 * r), (g 24, 8 * ps.length)] g d ∧
    Item (deep - start) (subsOf ps (N - deep)) 0 r q g d.dmem

/-- **Before the store of a record**: `cs` are the cosets of the first `i` sub-blocks, and `next` gave one more. -/
structure RebP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (L : List (BitVec 64 × Nat)) (cap : Nat) (cs : List Coset) (i r : Nat) (q : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends RebC rt σ0 m0 N start deep maxG nl n ps L g d where
  perm : L.Perm ((g 41, 48 * cap) :: (g 24, 8 * ps.length) :: (cs ++ [(⟨i, r, q⟩ : Coset)]).map Coset.blk)
  cos : Cosets (deep - start) (subsOf ps (N - deep)) i cs
  recs : RecsAt d.dmem (g 41) (deep - start) (subsOf ps (N - deep)) cs
  rows : RowsIn d.dmem (deep - start) (subsOf ps (N - deep)) cs
  item : Item (deep - start) (subsOf ps (N - deep)) i r q g d.dmem

/-- After the `malloc` of the records. -/
def AtNV (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 41 = 0 → Host.refuses) ∧ (g 41 = 0 ∨ ∃ r q L, RebP rt σ0 m0 N start deep maxG nl n ps L 4 [] 0 r q g d)

/-- With the block of the records. -/
def AtNW (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ r q L, RebP rt σ0 m0 N start deep maxG nl n ps L 4 [] 0 r q g d) ∧ g 33 = off (g 41) (48 * ([] : List Coset).length)

/-- The head of the loop over the cosets: the iterator is at the sub-block `i`. -/
def AtNL (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ L cap cs, RebI rt σ0 m0 N start deep maxG nl n ps L cap cs i g d) ∧ g 43 = off (g 24) (8 * i) ∧
    g 44 = BitVec.ofNat 64 ((subsOf ps (N - deep)).length - i) ∧ g 45 = BitVec.ofNat 64 i

end

end

public section

/-- The item where its ghosts and its rows are the same. -/
theorem Item.move {gg : Nat} {subs : List Nat} {i r : Nat} {q : BitVec 64} {g g' : Nat → BitVec 64} {d d' : DataMem}
    (h : Item gg subs i r q g d) {L : List (BitVec 64 × Nat)} (hs : SameBlks L d d') (hm : (q, 8 * r) ∈ L)
    (hg : ∀ j ∈ [24, 43, 44, 45, 46, 47, 48, 49, 50, 51], g' j = g j) : Item gg subs i r q g' d' :=
  { run := h.run, ne := h.ne
    rows := h.rows.same hs fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact hm
    g43 := by rw [hg 43 (by decide), hg 24 (by decide)]; exact h.g43
    g44 := (hg 44 (by decide)).trans h.g44
    g45 := (hg 45 (by decide)).trans h.g45
    g46 := (hg 46 (by decide)).trans h.g46
    g47 := (hg 47 (by decide)).trans h.g47
    g48 := (hg 48 (by decide)).trans h.g48
    g49 := (hg 49 (by decide)).trans h.g49
    g50 := (hg 50 (by decide)).trans h.g50
    g51 := (hg 51 (by decide)).trans h.g51 }

/-- The item from what `next` left. -/
theorem Item.of_yes {gg : Nat} {subs : List Nat} {i r oo oi : Nat} {q B p : BitVec 64} {g : Nat → BitVec 64} {d : DataMem}
    (h : NextYes d B p q oo oi i gg r (subs.drop i)) (hp : p = off (g 24) (8 * i))
    (h43 : g 43 = word d (B + BitVec.ofNat 64 oi)) (h44 : g 44 = word d (B + BitVec.ofNat 64 (oi + 8)))
    (h45 : g 45 = word d (B + BitVec.ofNat 64 248)) (h46 : g 46 = word d (B + BitVec.ofNat 64 oo))
    (h47 : g 47 = word d (B + BitVec.ofNat 64 (oo + 8))) (h48 : g 48 = word d (B + BitVec.ofNat 64 (oo + 16)))
    (h49 : g 49 = word d (B + BitVec.ofNat 64 (oo + 24))) (h50 : g 50 = word d (B + BitVec.ofNat 64 (oo + 32)))
    (h51 : g 51 = word d (B + BitVec.ofNat 64 (oo + 40))) : Item gg subs i r q g d := by
  have hle := run_le h.run
  have hget : ∀ t, (subs.drop i).getD t 0 = subs.getD (i + t) 0 := fun t => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]
  have back : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact
    { run := h.run, ne := h.ne
      rows := fun c hc t ht => by
        obtain rfl := List.mem_singleton.mp hc
        have ht : t < r := ht
        have hv := h.vals.2 t (by rw [List.length_map, List.length_take, List.length_drop]; omega)
        rw [List.getElem_map, List.getElem_take, List.getElem_drop] at hv
        show UsizeAt d _ (subs.getD (i + t) 0 % 2 ^ gg)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hv
      g43 := by rw [h43, word_of_usizeAt h.it, back, hp, off, off, addr_add, Nat.mul_add]
      g44 := by rw [h44, word_of_usizeAt h.itLen, List.length_drop, Nat.sub_sub]
      g45 := by rw [h45, word_of_usizeAt h.cnt]
      g46 := by rw [h46, word_of_usizeAt h.lo]
      g47 := by rw [h47, word_of_usizeAt h.hi]
      g48 := by rw [h48, word_of_usizeAt h.coset, hget, Nat.add_zero]
      g49 := by rw [h49, word_of_usizeAt h.cap]
      g50 := by rw [h50, word_of_usizeAt h.ptr, back]
      g51 := by rw [h51, word_of_usizeAt h.len] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn N start deep maxG nl n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {msg : List K} {ps : List Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {w : Nat}

/-- **The end of `dedup` in the terms of `RebC`.** -/
theorem AtZ.subs {d : MachineData} (h : AtZ rt σ0 m0 N start deep maxG nl n ps w g d) :
    g 28 = BitVec.ofNat 64 (subsOf ps (N - deep)).length ∧ Blks rt σ0 m0 [(g 24, 8 * ps.length)] d ∧
      ∀ i (h : i < (subsOf ps (N - deep)).length), UsizeAt d.dmem (off (g 24) (8 * i)) (subsOf ps (N - deep))[i] := by
  obtain ⟨⟨-, -, F, hK, hB, hN⟩, h28⟩ := h
  have hl := hK.list
  rw [show (List.range ps.length).map (subOf ps (N - deep)) = ps.map (· / 2 ^ (N - deep)) by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < ps.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    show ps.getD i 0 / _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl] at hl
  have hw : (subsOf ps (N - deep)).length = w := by
    have := congrArg List.length hl
    simpa using this.symm
  have hwc := hK.le
  refine ⟨by rw [hw]; exact h28, hB, fun i hi => ?_⟩
  have h1 := hN i (by omega)
  have h2 : (subsOf ps (N - deep))[i] = F i := by
    have := List.getElem_of_eq hl (i := i) (by simp; omega)
    simpa using this.symm
  rw [h2]
  exact h1

sym_walk wNY := run code jtR cutsR 344 cY.S

/-- **The assertions of `Rebuild::new`, and the first coset.** -/
theorem cY_step (hp : Placed code k) (hnext : NextSpec rt Sn) (hSn : Sn + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hR : RebuildOk N start deep maxG nl n msg.length)
    (hA0 : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) cZ (AtZ rt σ0 m0 N start deep maxG nl n ps w) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nA
      (AtNA rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) ∨ AllocAbort st') st := by
  have hS : 608 ≤ S := by omega
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  have hc0 : Std1 cZ = true := by decide +kernel
  have hc : Std1 cY = true := by decide +kernel
  have hA := to_whole hA0 hc0 hA0.m (B := cY) hA0.pc (σs := []) (lim := []) (by decide +kernel) (by decide +kernel) hc rfl rfl
    (by decide +kernel) rfl rfl (P' := AtZ rt σ0 m0 N start deep maxG nl n ps w) hA0.p
  generalize gOf [] (cZ.envAt k g st.data) = g at hA
  have hstd := hW1.std7' hS hc hA
  obtain ⟨h28, hB, hsubs⟩ := hA.p.subs
  obtain ⟨⟨hdf, f, -⟩, -⟩ := hA.p
  have hsd := hR.start_lt
  have hdN := hR.deep_le
  have hN := hR.N_le
  have h3 := hR.three
  have hmx := hR.max
  have hw0 : 0 < (subsOf ps (N - deep)).length := dedupConsec_pos (by simpa using hW1.ps0)
  have hwc := length_subsOf ps (N - deep)
  have hcl := hW1.cnt_lt
  have hM : maxG < 2 ^ 64 := hW.maxAt.1
  have hn64 : n < 2 ^ 64 := hW1.cwn.1
  have fx : ∀ {j : Nat} {v : BitVec 64}, (j, v) ∈ fixN N start deep maxG nl n ps.length → g j = v := fun h => f _ h
  have e22 : (Sym.var 22).eval (cY.envAt k g st.data) = BitVec.ofNat 64 n := fx (by simp [fixN])
  have e25 : (Sym.var 25).eval (cY.envAt k g st.data) = BitVec.ofNat 64 deep := fx (by simp [fixN])
  have e36 : (Sym.var 36).eval (cY.envAt k g st.data) = BitVec.ofNat 64 N := fx (by simp [fixN])
  have e38 : (Sym.var 38).eval (cY.envAt k g st.data) = BitVec.ofNat 64 start := fx (by simp [fixN])
  have e39 : (Sym.var 39).eval (cY.envAt k g st.data) = BitVec.ofNat 64 maxG := fx (by simp [fixN])
  have e40 : (Sym.var 40).eval (cY.envAt k g st.data) = BitVec.ofNat 64 nl := fx (by simp [fixN])
  have e8 : (Sym.var 8).eval (cY.envAt k g st.data) = BitVec.ofNat 64 msg.length := by
    rw [← hW.msgLen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hA.fixed.regs .r8
  have egg : (Sym.bin .sub .W64 (.var 25) (.var 38)).eval (cY.envAt k g st.data) = BitVec.ofNat 64 (deep - start) :=
    sub_ev e25 e38 (by omega)
  have e58 : (Sym.bin .shl .W64 (.lit 1) (.bin .sub .W64 (.var 25) (.var 38))).eval (cY.envAt k g st.data) =
      BitVec.ofNat 64 (2 ^ (deep - start)) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (Sym.eval _ _) = _
    rw [egg, ProverX64V3Clmul.Ntt.Transform.shl_nat (by omega) (by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), Nat.one_mul]
  have e57 : (Sym.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 36)) (.var 38)) (.lit 63)).eval
      (cY.envAt k g st.data) = BitVec.ofNat 64 (N - start) := by
    show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 ((Sym.var 36).eval _))
      ((Sym.var 38).eval _)) (BitVec.ofNat 64 63) = _
    rw [e36, e38]
    exact shift32 (by omega) (by omega)
  have hlen64 : msg.length < 2 ^ 64 := by rw [← hW.msgLen]; exact (reg m0 .r8).isLt
  have elen : (Sym.bin .shl .W64 (.var 40) (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 36)) (.var 38))
      (.lit 63))).eval (cY.envAt k g st.data) = BitVec.ofNat 64 msg.length := by
    show BinOp.apply .shl .W64 ((Sym.var 40).eval _) (Sym.eval _ _) = _
    rw [e40, e57, ProverX64V3Clmul.Ntt.Transform.shl_nat (by omega) (by rw [← hR.len]; exact hlen64), ← hR.len]
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNY ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_,
    fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h := hc1.1
    change (!_) = true at h
    rw [n8_ev e22, decide_eq_true hR.n8] at h
    cases h
  · have h := hc1.1
    change _ = true at h
    rw [ule_ev e25 e38 (by omega) (by omega), decide_eq_true_eq] at h
    omega
  · have h := hc1.1
    change _ = true at h
    rw [ult_ev e39 egg hM (by omega), decide_eq_true_eq] at h
    omega
  · have hm : (Sym.ite (.cmp .ult .W64 (.var 39) (.bin .sub .W64 (.var 25) (.var 38))) (.var 39)
        (.bin .sub .W64 (.var 25) (.var 38))).eval (cY.envAt k g st.data) = BitVec.ofNat 64 (deep - start) := by
      show (if (SBool.cmp .ult .W64 (.var 39) (.bin .sub .W64 (.var 25) (.var 38))).eval _ = true then _ else _) = _
      rw [ult_ev e39 egg hM (by omega), decide_eq_false (by omega), ite_eq_right (by decide)]
      exact egg
    have h := hc1.1
    change _ = true at h
    rw [ule_ev (m := N - (start + (deep - start))) (n := 2) (sub_ev e36 (add_ev e38 hm) (by omega)) rfl (by omega)
      (by decide), decide_eq_true_eq] at h
    omega
  · have h := hc1.1
    change (!_) = true at h
    rw [eq_ev e8 elen hlen64 hlen64, decide_eq_true rfl] at h
    cases h
  · have hb0 : (cY.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := hstd.frame'
    have u : ∀ {o : Nat} {v : Sym} {x : Nat}, (∀ t < 8, findWrite 0 (o + t) wNY.S5.mem = some (v, t)) → o + 8 ≤ 616 →
        v.eval (cY.envAt k g st.data) = BitVec.ofNat 64 x → x < 2 ^ 64 →
        UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) x := fun hf ho hv hx => by
      have := usize_leaf hm hb0 ho hf
      rwa [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    have a : ∀ {o o' : Nat}, (∀ t < 8, findWrite 0 (o + t) wNY.S5.mem = some (.ptr 0 o', t)) → o + 8 ≤ 616 →
        UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o)
          (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o').toNat := fun hf ho => by
      have := usize_leaf hm hb0 ho hf
      rwa [hstd.ptr] at this
    refine Eventually.mono (next_held hC hW1.al hSn hnext hA hc hstd (no_reg (by decide)) hdf hB hm hpc (B := nA) rfl rfl
      (oo := 496) (oi := 264) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ((hm.regs .rdi (.ptr 0 496) rfl).trans (hstd.ptr 496)) ((hm.regs .rsi (.ptr 0 264) rfl).trans (hstd.ptr 264))
      (p := g 24) (pb := g 24) (zb := 8 * ps.length) (op := 0) (n0 := 0) (gg := deep - start)
      (rest := (subsOf ps (N - deep)).drop 0) List.mem_cons_self (by have := hW1.ps0; omega) (BitVec.add_zero _).symm
      (by simp only [List.drop_zero]; omega) (fun i hi => ?_) (by omega) (by simp only [List.drop_zero]; omega)
      ⟨usize_leaf hm hb0 (v := .var 24) (by decide) (by decide +kernel), ?_, a (by decide +kernel) (by decide),
        a (by decide +kernel) (by decide), a (by decide +kernel) (by decide), a (by decide +kernel) (by decide),
        u (v := .lit 0) (by decide +kernel) (by decide) rfl (by decide), u (by decide +kernel) (by decide) egg (by omega),
        u (by decide +kernel) (by decide) e58 (Nat.pow_lt_pow_right (by decide) (by omega))⟩
      (σs := [(57, .bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 36)) (.var 38)) (.lit 63)),
        (58, .bin .shl .W64 (.lit 1) (.bin .sub .W64 (.var 25) (.var 38)))])
      (rM := [(0, 264, 43), (0, 272, 44), (0, 248, 45), (0, 496, 46), (0, 504, 47), (0, 512, 48), (0, 520, 49),
        (0, 528, 50), (0, 536, 51)]) (lim := [(0, 0, 608)])
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ _ j hj => ?_) (P' := AtNA rt σ0 m0 N start deep maxG nl n ps)
      fun d2 g' hg' hdf2 hs hres => ?_) fun _ h => h
    · simp only [List.drop_zero] at hi ⊢
      exact hsubs i hi
    · rw [List.drop_zero]
      exact u (v := .var 28) (by decide +kernel) (by decide) h28 (by omega)
    · simp only [keep7, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · subst hg'
      rcases hres with ⟨h0, -⟩ | ⟨r, q, hy, hB2⟩
      · rw [List.drop_zero] at h0
        rw [h0] at hw0
        cases hw0
      refine ⟨r, q, ⟨hdf2, fun p hp => ?_, hB2, List.mem_cons_of_mem _ List.mem_cons_self, fun i hi => ?_⟩, ?_⟩
      · simp only [fixR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp | rfl | rfl | rfl
        · refine Eq.trans ?_ (f p hp)
          simp only [fixN, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact h28
        · exact e57
        · exact e58
      · refine UsizeAt.of_eq (hsubs i hi) fun u hu => ?_
        rw [off, addr_add]
        exact hs _ List.mem_cons_self _ (by dsimp only; omega)
      · have hw : ∀ o, word d2.dmem ((cY.envAt k g st.data).base 0 + BitVec.ofNat 64 o) =
            word d2.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) := fun o => by rw [Env.base_eq hb0]
        exact Item.of_yes hy (BitVec.add_zero _).symm (hw 264) (hw 272) (hw 248) (hw 496) (hw 504) (hw 512) (hw 520)
          (hw 528) (hw 536)

/-! ## The store of a record -/

/-- `RebC` after a leaf that writes the frame only. -/
theorem RebC.leaf {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {L : List (BitVec 64 × Nat)} {Sy : SState}
    {st1 : MachineState} {g' : Nat → BitVec 64} (h : RebC rt σ0 m0 N start deep maxG nl n ps L g st.data)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hrs : c.rs.length ≤ 7) (hm : Match (c.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, 608)] = true)
    (hg : ∀ j ∈ keepR, g' j = g j) :
    RebC rt σ0 m0 N start deep maxG nl n ps L g' st1.data ∧ SameBlks L st.data.dmem st1.data.dmem := by
  have hC := hW.toArmPre.ctx hS
  have hstd := hW.toArmPre.std7' hS hc hA
  have hl : WriteOk 7 [1] c [(0, 0, 608)] = true := by
    simp only [WriteOk, List.all_cons, List.all_nil, size0 hc]
    decide
  have hs := h.blks.keep hC hA hstd hm hw hl (no_reg hrs)
  have hb := h.blks.leaf hC hA hstd hm hw hl fun r hr b z hb => by rw [no_reg hrs r hr] at hb; cases hb
  exact ⟨h.move hs h.mem hb h.mem ((df_leaf hm).trans h.df) hg, hs⟩

/-- **The store of the record** of the coset that `next` gave. -/
theorem RebP.store {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {L : List (BitVec 64 × Nat)} {Sy : SState}
    {st1 : MachineState} {g' : Nat → BitVec 64} {cap i r : Nat} {cs : List Coset} {q : BitVec 64}
    (h : RebP rt σ0 m0 N start deep maxG nl n ps L cap cs i r q g st.data)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hrs : c.rs = rs1 ++ [(33, 48)]) (h33 : g 33 = off (g 41) (48 * cs.length)) (hroom : cs.length < cap)
    (hm : Match (c.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, 608), (7, 0, 48)] = true)
    {vs : List Sym} (hvs : ∀ u < 6, ∀ t < 8, findWrite 7 (8 * u + t) Sy.mem = some (vs.getD u (.lit 0), t))
    (hev : vs.map (·.eval (c.envAt k g st.data)) = [g 46, g 47, g 48, g 49, g 50, g 51])
    (hg : ∀ j ∈ 41 :: keepR, g' j = g j) (h42 : g' 42 = BitVec.ofNat 64 cap)
    (h52 : g' 52 = BitVec.ofNat 64 (cs.length + 1)) (h53 : g' 53 = BitVec.ofNat 64 (48 * (cs.length + 1) + 40)) :
    RebI rt σ0 m0 N start deep maxG nl n ps L cap (cs ++ [⟨i, r, q⟩]) (i + r) g' st1.data := by
  have hC := hW.toArmPre.ctx hS
  have hstd := hW.toArmPre.std7' hS hc hA
  have h41 : g' 41 = g 41 := hg 41 (by decide)
  have h24 : g' 24 = g 24 := hg 24 (by decide)
  have hr7 : (c.regions g)[7]? = some (g 33, 48) := by rw [Cut.regions_get, hrs]; rfl
  have hl : WriteOk 7 [1] c [(0, 0, 608), (7, 0, 48)] = true := by
    simp only [WriteOk, List.all_cons, List.all_nil, size0 hc, sizeAt_of hr7]
    decide
  have hrec : (g 41, 48 * cap) ∈ L := h.perm.mem_iff.mpr List.mem_cons_self
  have hap := h.perm.pairwise_iff (R := fun a b : BitVec 64 × Nat => Apart a.1 a.2 b.1 b.2)
    (fun h => by unfold Apart at h ⊢; omega) |>.mp h.blks.apart
  rw [List.pairwise_cons] at hap
  obtain ⟨σ, hrt, hlv, hnb⟩ := id h.blks
  have hnwR := (hnb _ hrec).2.2.2.1
  have hsz := (hrt.1.2.1.2.2 _ (by rw [hlv]; exact List.mem_append_left _ hrec)).2.2.2.1
  dsimp only at hsz hnwR
  have hnw : NoWrap (g 33) 48 := by
    rw [h33]
    unfold NoWrap at hnwR ⊢
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  have hb := h.blks.leaf hC hA hstd hm hw hl fun r hr b z hb => by
    have hl := regions_lt (B := c.toCut) hb
    rw [hrs] at hl
    obtain rfl : r = 7 := by have : r < 8 := hl; omega
    rw [hr7] at hb
    cases hb
    exact ⟨_, hrec, 48 * cs.length, h33, by dsimp only; omega⟩
  -- the bytes off the record's place
  have keep : ∀ {b : BitVec 64 × Nat}, b ∈ (g 24, 8 * ps.length) :: (cs ++ [(⟨i, r, q⟩ : Coset)]).map Coset.blk → ∀ j < b.2,
      st1.data.dmem.get? (b.1 + BitVec.ofNat 64 j) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun {b} hb j hj => by
    have hbL : b ∈ L := h.perm.mem_iff.mpr (List.mem_cons_of_mem _ hb)
    have hnwb := (hnb b hbL).2.2.2.1
    have ha := hap.1 b hb
    refine blk_keep hC hA hc h.blks hm hr7 hnw (Nat.le_refl _) hw hbL hj fun t _ ht he => ?_
    have he := congrArg BitVec.toNat he
    unfold NoWrap at hnwb hnwR
    unfold Apart at ha
    dsimp only at ha
    rw [h33, off, addr_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at he
    omega
  have hs : SameBlks ((g 24, 8 * ps.length) :: (cs ++ [(⟨i, r, q⟩ : Coset)]).map Coset.blk) st.data.dmem st1.data.dmem :=
    fun b hb j hj => keep hb j hj
  have hC' := h.toRebC.move hs List.mem_cons_self hb h.mem ((df_leaf hm).trans h.df) fun j hj =>
    hg j (List.mem_cons_of_mem _ hj)
  have hle := run_le h.item.run
  have hwc := length_subsOf ps (N - deep)
  have hcl := hW.toArmPre.cnt_lt
  have hi := h.cos.get.1
  have hro := h.item.run.1
  refine ⟨hC', by rw [h41, h24]; exact h.perm, h.cos.snoc h.item.run h.item.ne, ?_, ?_, by omega, ?_, h42, ?_, ?_⟩
  · rw [h41]
    refine RecsAt.snoc (h.recs.move fun t ht => ?_) fun u hu => ?_
    · refine blk_keep hC hA hc h.blks hm hr7 hnw (Nat.le_refl _) hw hrec (j := t) (by dsimp only; omega)
        fun y _ hy he => ?_
      have he := congrArg BitVec.toNat he
      unfold NoWrap at hnwR
      dsimp only at he
      rw [h33, off, addr_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at he
      omega
    · have h1 := usize_leaf (off := 8 * u) hm (show (c.envAt k g st.data).regions[7]? = _ from hr7) (by omega)
        (hvs u hu)
      rw [h33] at h1
      have hsub : (subsOf ps (N - deep)).getD i 0 < 2 ^ 64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact (h.toRebC.subs i (by omega)).1
      have hdv := Nat.div_le_self ((subsOf ps (N - deep)).getD i 0) (2 ^ (deep - start))
      have hv : (vs.getD u (.lit 0)).eval (c.envAt k g st.data) =
          [g 46, g 47, g 48, g 49, g 50, g 51].getD u 0 := by
        have hl6 : vs.length = 6 := by simpa using congrArg List.length hev
        rw [← hev, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hv, h.item.g46, h.item.g47, h.item.g48, h.item.g49, h.item.g50, h.item.g51] at h1
      have e : ([BitVec.ofNat 64 i, BitVec.ofNat 64 (i + r),
          BitVec.ofNat 64 ((subsOf ps (N - deep)).getD i 0 / 2 ^ (deep - start)), BitVec.ofNat 64 r, q,
          BitVec.ofNat 64 r].getD u 0).toNat = (recordW (deep - start) (subsOf ps (N - deep)) ⟨i, r, q⟩).getD u 0 := by
        match u, hu with
        | 0, _ => exact Nat.mod_eq_of_lt (by omega)
        | 1, _ => exact Nat.mod_eq_of_lt (by omega)
        | 2, _ => exact Nat.mod_eq_of_lt (by omega)
        | 3, _ => exact Nat.mod_eq_of_lt (by omega)
        | 4, _ => rfl
        | 5, _ => exact Nat.mod_eq_of_lt (by omega)
      rw [e] at h1
      exact h1
  · intro x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · exact h.rows.same hs (fun y hy => List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ hy))) x hx'
    · exact h.item.rows.same hs (fun y hy => List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ hy)))
        x hx'
  · rw [List.length_append, List.length_singleton]
    omega
  · rw [h52, List.length_append, List.length_singleton]
  · rw [h53, List.length_append, List.length_singleton]

/-! ## The first record -/

sym_walk wNA := run code jtR cutsR 394 nA.S

/-- **The `malloc` of the records.** -/
theorem nA_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nA (AtNA rt σ0 m0 N start deep maxG nl n ps) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nV
      (AtNV rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) st := by
  have hS : 608 ≤ S := by omega
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  have hc : Std1 nA = true := by decide +kernel
  have hstd := hW1.std7' hS hc hA
  obtain ⟨r, q, hB, hI⟩ := hA.p
  have hle := run_le hI.run
  have hwc := length_subsOf ps (N - deep)
  have hcl := hW1.cnt_lt
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNA ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h := hc1.1
    change _ = true at h
    rw [eq_ev (env := nA.envAt k g st.data) (a := .var 49) (b := .lit 18446744073709551615) hI.g49 rfl (by omega)
      (by decide), decide_eq_true_eq] at h
    omega
  · refine malloc_held hC hW1.al hSr hmal hA hc hstd (no_reg (by decide)) hB.df hB.blks hm hpc (B := nV) rfl rfl
      (z := 192) (by rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 192) rfl]; rfl) (by decide) (σs := []) (j := 41) (lim := [(0, 0, 608)])
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (by decide +kernel) fun d2 g' hg' hdf2 hs hres => ?_
    refine ⟨fun h0 => ProverAsm.Runtime.cause_of_null hres h0, ?_⟩
    rcases hres with ⟨h0, -⟩ | ⟨h0, hb⟩
    · exact .inl h0
    have hk : ∀ j ∈ 24 :: 43 :: 44 :: 45 :: 46 :: 47 :: 48 :: 49 :: 50 :: 51 :: keepR, g' j = g j := fun j hj => by
      subst hg'
      exact ghostsKept_gC (js := 24 :: 43 :: 44 :: 45 :: 46 :: 47 :: 48 :: 49 :: 50 :: 51 :: keepR) (by decide +kernel) hj
    have h24 : g' 24 = g 24 := hk 24 (by decide)
    refine .inr ⟨r, q, _, { toRebC := hB.move hs hB.mem hb ?_ hdf2 fun j hj => hk j ?_
                            perm := ?_
                            cos := .nil
                            recs := fun _ h => absurd h (Nat.not_lt_zero _)
                            rows := fun _ h => by cases h
                            item := hI.move hs List.mem_cons_self fun j hj => hk j ?_ }⟩
    · exact List.mem_cons_of_mem _ hB.mem
    · revert j; decide
    · rw [h24]
      exact (List.Perm.swap _ _ _).cons _
    · revert j; decide

sym_walk wNV := run code jtR cutsR 404 nV.S

/-- **The block of the records is there.** -/
theorem nV_step (hp : Placed code k) (hS : 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nV (AtNV rt σ0 m0 N start deep maxG nl n ps) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nW
      (AtNW rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) st := by
  have hc : Std1 nV = true := by decide +kernel
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNV ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc0, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.of_raw hpc.1 (by
      rw [show reg st1.data .rdi = 8#64 from hm.regs .rdi (.lit 8) rfl]
      decide) (hA.p.1 ((zero_test (.var 41) hc0.1).mp rfl))))
  · have h0 : g 41 ≠ 0 := fun h => by
      have := (zero_test (env := nV.envAt k g st.data) (.var 41) ht.1).mpr h
      cases this
    obtain ⟨r, q, L, hP⟩ := hA.p.2.resolve_left h0
    have hok : edgeOk2 [(33, .var 41)] nV nW 7 wNV.S1 [(0, 0, 608)] = true := by decide +kernel
    obtain ⟨h1, hs⟩ := hP.toRebC.leaf hW hS hA hc (by decide) hm (edgeOk2_within hok)
      (g' := gOf [(33, .var 41)] (nV.envAt k g st.data)) fun j hj => ghostsKept_gOf (by decide +kernel) hj
    have hmr : (g 41, 48 * 4) ∈ L := hP.perm.mem_iff.mpr List.mem_cons_self
    obtain ⟨σ, -, -, hnb⟩ := h1.blks
    have hnb' := (hnb _ hmr).2.2.sub (o := 0) (n' := 48) (show 0 + 48 ≤ 48 * 4 by decide) (by decide)
    refine .done _ (.inr ⟨_, to_edge (B := nW) hA hc hm hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
      (by decide +kernel) rfl (fun p hp => ?_) (fresh_new hW.toArmPre hS (σ := σ) (gr := 33) (z := 48) (by decide)
        (by decide +kernel) rfl rfl ((fix7 hA hc).kept fun j hj => ghostsKept_gOf (by decide +kernel) hj) ?_)
      ⟨⟨r, q, L, { toRebC := h1
                   perm := hP.perm
                   cos := .nil
                   recs := fun _ h => absurd h (Nat.not_lt_zero _)
                   rows := fun _ h => by cases h
                   item := hP.item.move hs (hP.perm.mem_iff.mpr
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) fun j hj =>
                    ghostsKept_gOf (js := [24, 43, 44, 45, 46, 47, 48, 49, 50, 51]) (by decide +kernel) hj }⟩,
        (BitVec.add_zero _).symm⟩⟩)
    · obtain rfl := List.mem_singleton.mp hp
      show g 41 = _ + BitVec.ofInt 64 0
      rw [Env.base_eq (show (nW.envAt k (gOf [(33, .var 41)] (nV.envAt k g st.data)) st1.data).regions[7]? =
        some (g 41, 48) from rfl)]
      exact (BitVec.add_zero _).symm
    · rw [BitVec.add_zero] at hnb'
      exact hnb'

sym_walk wNW := run code jtR cutsR 406 nW.S

/-- **The first record.** -/
theorem nW_step (hp : Placed code k) (hS : 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nW (AtNW rt σ0 m0 N start deep maxG nl n ps) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ i g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nL
      (AtNL rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) st := by
  have hc : Std1 nW = true := by decide +kernel
  obtain ⟨⟨r, q, L, hP⟩, h33⟩ := hA.p
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNW ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : edgeOk2 [(42, .lit 4), (52, .lit 1), (53, .lit 88)] nW nL 7 wNW.S0 [(0, 0, 608), (7, 0, 48)] = true := by
    decide +kernel
  have h1 := hP.store hW hS hA hc rfl h33 (by decide) hm (edgeOk2_within hok)
    (vs := [.var 46, .var 47, .var 48, .var 49, .var 50, .var 51]) (by decide +kernel) rfl
    (g' := gOf [(42, .lit 4), (52, .lit 1), (53, .lit 88)] (nW.envAt k g st.data))
    (fun j hj => ghostsKept_gOf (by decide +kernel) hj) rfl rfl rfl
  exact .done _ ⟨0 + r, _, to_edge (B := nL) hA hc hm hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
    (by decide +kernel) (al := []) rfl (fun p hp => by cases hp) (fresh2_none (by decide))
    ⟨⟨L, 4, _, h1⟩, hP.item.g43, hP.item.g44, hP.item.g45⟩⟩

/-- **From `dedup` to the first record.** -/
theorem first_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S) (hnext : NextSpec rt Sn)
    (hSn : Sn + 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hR : RebuildOk N start deep maxG nl n msg.length) (h : Deduped rt σ0 m0 N start deep maxG nl n ps k S st) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ i g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nL
      (AtNL rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) st := by
  have hS : 608 ≤ S := by omega
  obtain ⟨w, g, hA⟩ := h
  refine Eventually.bind (cY_step hp hnext hSn hW hR hA) fun _ h => ?_
  rcases h with ⟨g, h⟩ | h
  swap
  · exact .done _ (.inl h)
  refine Eventually.bind (nA_step hp hmal hSr hW h) fun _ ⟨g, h⟩ => ?_
  refine Eventually.bind (nV_step hp hS hW h) fun _ h => ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ (.inl h)
  exact Eventually.mono (nW_step hp hS hW h) fun _ h => .inr h

end

end

end ProverAsm.Commit.X64.Rows
