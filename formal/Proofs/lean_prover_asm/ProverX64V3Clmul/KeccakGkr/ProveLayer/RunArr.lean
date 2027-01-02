module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.TaskSum
public import ProverAsm.Model.KeccakGkr.Callees.BucketSums

/-!
# Walks that write blocks, and arrays of words (x86-64)

- `AtL.goW`: a walk that stays in the body and writes the frame and blocks, with facts on its terms (`withB`), as the frame's alignment (`frAl`);
- `wrote`, `Went.wr`: a leaf's writes of any width;
- `Arr`: an array of words of `w` bytes; `Arr.set`, `Arr.push`, `Arr.agree`;
- `apart_sub`, `LRun.blk_apart`, `LRun.claim_apart`: parts of two blocks, and of a block and the claim, are apart.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- `S` with the facts `bd` on its terms. -/
def withB (bd : List (Sym × Nat)) (S : SState) : SState := { S with bounds := bd }

/-- The frame is aligned to `16`. -/
def frAl : Sym × Nat := alignFact 0 16

/-- The leaf stays in the body. -/
def To.body (T : To) : Bool := decide (T.rsp = 16) && match T.stop with | .at _ => true | .stuck _ => true | _ => false

/-- The leaf's writes: region, offset, number of bytes, value. -/
def wrote (l : List (Nat × Nat × Nat × Sym)) (S : SState) : Bool := l.all fun w ↦ decide (w.2.1 + w.2.2.1 ≤ szOf S w.1) && wroteAt w.1 w.2.1 w.2.2.1 w.2.2.2 S.mem

/-- **The words `f 0`, ..., `f (n - 1)` from `p`**, of `w` bytes each. -/
def Arr (w : Nat) (dm : DataMem) (p : BitVec 64) (n : Nat) (f : Nat → Nat) : Prop := ∀ i < n, WordAt dm (p + BitVec.ofNat 64 (w * i)) w (f i)

end

public section

/-! ## Arrays -/

section
variable {w : Nat} {d d' : DataMem} {p : BitVec 64} {n : Nat} {f : Nat → Nat}

theorem mul_slot {w a i : Nat} (h : a < i) : w * a + w ≤ w * i := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ h

/-- The same bytes at another place. -/
theorem Arr.move {p' : BitVec 64} (h : Arr w d p n f) (ha : ∀ j < w * n, d'.get? (p' + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) : Arr w d' p' n f := fun i hi ↦ by
  have hs := mul_slot (w := w) hi
  refine ⟨fun t ht ↦ ?_, Eq.trans ?_ (h i hi).2⟩
  · have := (h i hi).1 t ht
    rw [Prove.add_add_ofNat] at this ⊢
    rw [ha _ (by omega)]
    exact this
  · unfold wordOf
    congr 1
    refine List.map_congr_left fun t ht ↦ ?_
    have := List.mem_range.mp ht
    rw [Prove.add_add_ofNat, Prove.add_add_ofNat, ha _ (by omega)]

theorem Arr.agree (h : Arr w d p n f) (ha : ∀ j < w * n, d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) : Arr w d' p n f := fun i hi ↦ (h i hi).of_agree fun t ht ↦ by
  rw [Prove.add_add_ofNat]
  exact ha _ (by have := mul_slot (w := w) hi; omega)

theorem Arr.set (h : Arr w d p n f) {a v : Nat} (hv : WordAt d' (p + BitVec.ofNat 64 (w * a)) w v)
    (ha : ∀ j < w * n, j < w * a ∨ w * a + w ≤ j → d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) : Arr w d' p n (Function.update f a v) := fun i hi ↦ by
  by_cases e : i = a
  · subst e
    rw [Function.update_self]
    exact hv
  · rw [Function.update_of_ne e]
    refine (h i hi).of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    have := mul_slot (w := w) hi
    refine ha _ (by omega) ?_
    rcases Nat.lt_or_gt_of_ne e with h1 | h1
    · have := mul_slot (w := w) h1; omega
    · have := mul_slot (w := w) h1; omega

/-- The words `a`, ..., `a + m - 1` are new. -/
theorem Arr.put {g : Nat → Nat} (h : Arr w d p n f) (a m : Nat) (hv : ∀ i < n, a ≤ i → i < a + m → WordAt d' (p + BitVec.ofNat 64 (w * i)) w (g i)) (hg : ∀ i < n, i < a ∨ a + m ≤ i → g i = f i)
    (ha : ∀ j < w * n, j < w * a ∨ w * (a + m) ≤ j → d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) : Arr w d' p n g := fun i hi ↦ by
  by_cases e : a ≤ i ∧ i < a + m
  · exact hv i hi e.1 e.2
  · rw [hg i hi (by omega)]
    refine (h i hi).of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    have := mul_slot (w := w) hi
    refine ha _ (by omega) ?_
    rcases Nat.lt_or_ge i a with h1 | h1
    · have := mul_slot (w := w) h1; omega
    · have := Nat.mul_le_mul_left w (show a + m ≤ i by omega); omega

theorem Arr.push (h : Arr w d p n f) (hv : WordAt d' (p + BitVec.ofNat 64 (w * n)) w (f n)) (ha : ∀ j < w * n, d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) :
    Arr w d' p (n + 1) f := fun i hi ↦ by
  rcases Nat.lt_or_ge i n with h1 | h1
  · exact h.agree ha i h1
  · obtain rfl : i = n := by omega
    exact hv

theorem Arr.congr {g : Nat → Nat} (h : Arr w d p n f) (e : ∀ i < n, f i = g i) : Arr w d p n g := fun i hi ↦ e i hi ▸ h i hi

end

/-! ## Regions that are apart -/

/-- Parts of two ranges that are apart. -/
theorem apart_sub {p p' : BitVec 64} {n n' o o' m m' : Nat} (h : Apart p n p' n') (hp : NoWrap p n) (hp' : NoWrap p' n') (h0 : 0 < m) (h0' : 0 < m') (ho : o + m ≤ n) (ho' : o' + m' ≤ n') :
    Apart (p + BitVec.ofNat 64 o) m (p' + BitVec.ofNat 64 o') m' := by
  unfold NoWrap at hp hp'
  unfold Apart at h ⊢
  rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`n` bytes at `p` in the region `b`.** -/
@[expose] def Sub (b : Region) (p : BitVec 64) (n : Nat) : Prop := ∃ u, p = b.1 + BitVec.ofNat 64 u ∧ u + n ≤ b.2

theorem Sub.refl (b : Region) : Sub b b.1 b.2 := ⟨0, (BitVec.add_zero _).symm, by omega⟩

theorem Sub.inR {b : Region} {p q : BitVec 64} {n o m : Nat} (h : Sub b p n) (ho : o + m ≤ n) (hq : InRange (p + BitVec.ofNat 64 o) m q) : InRange b.1 b.2 q := by
  obtain ⟨u, rfl, hu⟩ := h
  rw [Prove.add_add_ofNat] at hq
  exact inRange_sub hq (by omega)

theorem Sub.at {b : Region} {p : BitVec 64} {n j : Nat} (h : Sub b p n) (hj : j < n) (_ : NoWrap b.1 b.2) : InRange b.1 b.2 (p + BitVec.ofNat 64 j) := by
  obtain ⟨u, rfl, hu⟩ := h
  rw [Prove.add_add_ofNat]
  exact inRange_of_lt _ (by unfold NoWrap at *; omega)

/-- Two regions, the first only read. -/
theorem ap_two {r s : BitVec 64 × Nat} (h : Apart s.1 s.2 r.1 r.2) : ∀ i j a b, [r, s][i]? = some a → [r, s][j]? = some b → i ≠ j → i + 1 ∉ [1] → Apart a.1 a.2 b.1 b.2
  | 0, _, _, _, _, _, _, hn => absurd (List.mem_singleton_self _) hn
  | 1, 0, _, _, ha, hb, _, _ => by cases ha; cases hb; exact h
  | 1, 1, _, _, _, _, h, _ => absurd rfl h
  | 1, _ + 2, _, _, _, h, _, _ => by cases h
  | _ + 2, _, _, _, h, _, _, _ => by cases h

/-- One region is apart from the others. -/
theorem ap_one (r : BitVec 64 × Nat) (ro : List Nat) : ∀ i j a b, [r][i]? = some a → [r][j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2
  | 0, 0, _, _, _, _, h, _ => absurd rfl h
  | 0, _ + 1, _, _, _, h, _, _ => by cases h
  | _ + 1, _, _, _, h, _, _, _ => by cases h

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

theorem LRun.blk_apart (h : LRun c lines bl sp' pf' pv σc d) {b b' : Region} (hb : b ∈ bl) (hb' : b' ∈ bl) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 :=
  haveI : Std.Symm fun a b : Region ↦ Apart a.1 a.2 b.1 b.2 := ⟨fun _ _ h ↦ Or.symm h⟩
  h.blApart.forall hb hb' hne

theorem LRun.blk_off (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {b b' : Region} (hb : b ∈ bl) (hb' : b' ∈ bl) (hne : b ≠ b') {q : BitVec 64} (hq : InRange b'.1 b'.2 q) : ¬InRange b.1 b.2 q :=
  ProverX64V3Clmul.Runtime.not_inRange_of_apart (h.blk_apart hb hb' hne) (h.block_reg he hb).2.2.1 (h.block_reg he hb').2.2.1 hq

theorem LRun.claim_apart (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap a n) (hq : ∀ q, InRange a n q → ClB c q) :
    Apart b.1 b.2 a n :=
  apart_of_off hw (h.block_reg he hb).2.2.1 hn (h.block_reg he hb).1 fun q h1 h2 ↦ (he.prov_off ((h.blocks _ hb).2.2 q h2)).2.2 (clb_rs (hq q h1))

theorem Sub.reg (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) {p : BitVec 64} {n o m : Nat} (hs : Sub b p n) (h0 : 0 < m) (ho : o + m ≤ n) : Reg1 c.dc d (p + BitVec.ofNat 64 o, m) := by
  obtain ⟨u, rfl, hu⟩ := hs
  rw [Prove.add_add_ofNat]
  exact (h.block_reg he hb).sub h0 (by omega)

/-- Parts of two blocks are apart. -/
theorem Sub.apart (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {b b' : Region} (hb : b ∈ bl) (hb' : b' ∈ bl) (hne : b ≠ b') {p p' : BitVec 64} {n n' o o' m m' : Nat} (hs : Sub b p n) (hs' : Sub b' p' n') (h0 : 0 < m) (h0' : 0 < m')
    (ho : o + m ≤ n) (ho' : o' + m' ≤ n') : Apart (p + BitVec.ofNat 64 o) m (p' + BitVec.ofNat 64 o') m' := by
  obtain ⟨u, rfl, hu⟩ := hs
  obtain ⟨u', rfl, hu'⟩ := hs'
  rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
  exact apart_sub (h.blk_apart hb hb' hne) (h.block_reg he hb).2.2.1 (h.block_reg he hb').2.2.1 h0 h0' (by omega) (by omega)

end

/-! ## Values -/

section

/-- A byte of a word. -/
theorem byte_ap (x : BitVec 64) {s : Nat} (hs : s < 64) : UnOp.apply (.zext .W8) .W32 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 s)) = BitVec.ofNat 64 ((x.toNat >>> s) % 256) := by
  conv => lhs; rw [show x = BitVec.ofNat 64 x.toNat from by simp]
  rw [ProverX64V3Clmul.Trace.shr_apply x.isLt s hs, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  have : x.toNat / 2 ^ s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  simp only [UnOp.apply, ext, low, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i : Nat} {st : MachineState}

omit [Host] in
theorem frAl_ok [Kraken.Labels] (he : LEntry c) {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} : (frAl.1.eval (VEnv m c.dc rs ro vs ret)).toNat < frAl.2 := by
  show (BinOp.apply .and .W64 (c.l + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, he.l_ok.1]
  decide

/-- **A write of a leaf**, of any width. -/
theorem Went.wr {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {l : List (Nat × Nat × Nat × Sym)} (hT : T.more = wrote l) {r o n : Nat} {v : Sym} (h : (r, o, n, v) ∈ l)
    {b : BitVec 64} {sz x : Nat} (hb : env.regions[r]? = some (b, sz)) (ho : o + n ≤ sz) (hx : (v.eval env).toNat = x) (hlt : x < 256 ^ n) : WordAt st'.data.dmem (b + BitVec.ofNat 64 o) n x := by
  obtain ⟨S, hm, h1⟩ := W.raw
  rw [hT] at h1
  have h2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 _ h)).2
  refine wordAt_of_digits hlt fun i hi ↦ ?_
  have := hm.bytesAt_write hb ho (wroteAt_get h2) i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul, hx]

/-- What a walk leaves of the part `p` of a block: all but its slot at `o`. -/
theorem Went.off {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc st.data) {b : Region} (hb : b ∈ bl) {p : BitVec 64} {n o m r : Nat} (hs : Sub b p n)
    {l : List (Nat × Nat)} (hT : T.hp = [(r, l)]) (hr : env.regions[r]? = some (p + BitVec.ofNat 64 o, m)) (ho : o + m ≤ n) {j : Nat} (hj : j < n) (h : j < o ∨ o + m ≤ j) :
    st'.data.dmem.get? (p + BitVec.ofNat 64 j) = st.data.dmem.get? (p + BitVec.ofNat 64 j) := by
  have hw : b.1.toNat + b.2 ≤ 2 ^ 64 := (R.block_reg he hb).2.2.1
  obtain ⟨u, hu, hn⟩ := id hs
  exact R.block_keep he hb W.lst (hs.at hj hw) id fun hq ↦ not_part h (by omega) (by omega) (heap1 hT hr hq)

/-- What a walk keeps, in the bounds of its loop. -/
theorem Went.kd {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {rs : List Reg64} {dr : List (Nat × Nat)} {D : BitVec 64 → Prop} (hr : T.rsp = 16) (h : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs)
    (hf : ∀ x ∈ (0, 16) :: T.fr, x ∈ dr) (hD : ∀ q, T.Heap env q → D q) (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r := by intro r; rfl) : Ke c rs dr (fun _ ↦ False) D σc σc st st' :=
  (W.ke hr h e).mono (fun _ h ↦ h) hf (fun _ h ↦ h) hD

omit [Host] in
/-- Two turns of a loop. -/
theorem Ke.tt [Kraken.Labels] {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ0 σ1 σ2 : RtState} {s0 s1 s2 : MachineState} (h : Ke c rs dr G D σ0 σ1 s0 s1) (h' : Ke c rs dr G D σ1 σ2 s1 s2) : Ke c rs dr G D σ0 σ2 s0 s2 :=
  (h.trans h').mono (fun _ h ↦ h) (fun _ h ↦ (List.mem_append.mp h).elim id id) (fun _ h ↦ h.elim id id) fun _ h ↦ h.elim id id

/-- **A walk that stays in the body**, from its registers, words, vector registers and facts. -/
theorem AtL.goW {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st)
    (rs : List (BitVec 64 × Nat)) (vs : Nat → BitVec 64) {ro ss : List Nat} {known : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)}
    {vr : List (RegMm × List Sym)} {bd : List (Sym × Nat)} {dead : List (SBool × Bool)} {Ts : List To}
    (hw : ∃ lv, run code jt cuts i (withB bd (withV vr (vS ss ro ((.rsp, .ptr 0 16) :: known) ws [] al))) = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true) (hs : RegionsOk ss rs)
    (hT : Ts.all To.body = true) (hrs : AllOf (Reg1 c.dc st.data) rs) (hap : ∀ i j a b, rs[i]? = some a → rs[j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2)
    (hk : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (VEnv st.data c.dc rs ro vs)) known)
    (hws : AllOf (fun w ↦ WordAt st.data.dmem ((VEnv st.data c.dc rs ro vs).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv st.data c.dc rs ro vs)).toNat) ws)
    (hal : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs) = (VEnv st.data c.dc rs ro vs).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hv : AllOf (fun p ↦ Lanes (st.data.zmms.get512 p.1) (p.2.map (·.eval (VEnv st.data c.dc rs ro vs)))) vr)
    (hbd : AllOf (fun p ↦ (p.1.eval (VEnv st.data c.dc rs ro vs)).toNat < p.2) bd)
    (hd : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs) ≠ p.2) dead) (hB : AllOf (fun T ↦ ∀ q, T.Heap (VEnv st.data c.dc rs ro vs) q → Ours c bl q) Ts)
    {R : MachineState → Prop} (cont : AllOf (fun T ↦ ∀ st', AtL k c lines bl sp' pf' pv σc T.stop.ix st' → Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc rs ro vs) T st st' → Eventually (step1 Host.exe) R st') Ts) :
    Eventually (step1 Host.exe) R st := by
  have hpl : ∀ T ∈ Ts, T.rsp = 16 ∧ (T.stop = .at T.stop.ix ∨ T.stop = .stuck T.stop.ix) := fun T h ↦ by
    have := List.all_eq_true.mp hT T h
    simp only [To.body, Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, ?_⟩
    have h3 := this.2
    split at h3
    · next h => rw [h]; exact .inl rfl
    · next h => rw [h]; exact .inr rfl
    · cases h3
  have L := H.run.lst he H.rsp H.df
  have h0 : Match (VEnv st.data c.dc rs ro vs) (vS ss ro ((.rsp, .ptr 0 16) :: known) ws [] al) st.data :=
    vS_match hs (fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact H.rsp
      · exact mem_of_allOf hk hp) (fun w hw ↦ mem_of_allOf hws hw) (fun p hp ↦ absurd hp List.not_mem_nil) fun p hp ↦ mem_of_allOf hal hp
  have h1 : Match (VEnv st.data c.dc rs ro vs) (withB bd (withV vr (vS ss ro ((.rsp, .ptr 0 16) :: known) ws [] al))) st.data :=
    { h0 with vregs := fun r ls h ↦ ok_of_lanes (mem_of_allOf hv (vlookup_mem h)), bounds := fun x n hx ↦ mem_of_allOf hbd hx }
  refine H.run.goD hp he H.rsp H.df H.pc (env := VEnv st.data c.dc rs ro vs) rfl rfl rfl (L.wfV (fun e he ↦ mem_of_allOf hrs he) hap) h1 (fun p hp ↦ mem_of_allOf hd hp) hw (fun T hT ↦ ?_)
    (fun T hT ↦ mem_of_allOf hB hT) fun T hT st' W ↦ mem_of_allOf cont hT st' (W.at he H (mem_of_allOf hB hT) (hpl T hT).2 (hpl T hT).1) W
  rcases (hpl T hT).2 with e | e <;> rw [e] <;> trivial

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.goW
