module

public import ProverAsm.Bus.X64.Table.Prove.Window
public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
public import ProverAsm.Bus.X64.BodyKit.RawVec
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# What the cuts inside `Form::new` share

- `Ctx`: the call, the table that is built, the parts that do not change. `Bld X σ' bl st`: the body with the blocks `bl` of the form under construction, and the words that the loop over the tables keeps.
- `Ws d p f n`: `n` words from `p`, word `w` is `f w`. `recW K r l`: the words of the records `l`, `K` words each.
- `form_walk`: a walk whose leaves write the frame alone or a window of one held block.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The call and the table that is built**: table `i`, the code at `k`, the blocks of the tables before it, the proof's block, and the state from which the stretch runs. -/
structure Ctx where
  c : TCall
  k : Nat
  i : Nat
  lines : Nat → BitVec 64 × Nat
  P : Ptrs
  pv : VecHdr
  s0 : MachineState

/-- The table's input. -/
abbrev Ctx.t (X : Ctx) : TableInputData := X.c.a.ts.getD X.i default
/-- Its buffers. -/
abbrev Ctx.b (X : Ctx) : TableInputBufs := X.c.a.bufs.getD X.i default
/-- The address of its record. -/
abbrev Ctx.recd (X : Ctx) : BitVec 64 := off (reg X.c.m0 .rsi) (96 * X.i)
/-- The number of columns. -/
abbrev Ctx.n (X : Ctx) : Nat := X.t.coeffs.length
/-- The held blocks that do not change while the table is built. -/
abbrev Ctx.rest (X : Ctx) : List (BitVec 64 × Nat) := X.P.tabs ++ X.pv.block 1

structure Good [Host] (X : Ctx) : Prop where
  he : Entry X.c
  H : HomeC X.c
  hp : Placed tableCode X.k
  lt : X.i < 6

/-- The words of the frame that stay while a table is built. -/
def baseOs : List Nat := [632, 440, 1936, 1712, 672, 1064, 1072, 1728, 1760, 896, 904, 912, 920, 1024, 1032, 1040, 1048, 1440, 1448, 1456, 1464, 1088, 320, 680, 352]

/-- **What the loop over the tables keeps in the frame**, with the words of this table's input. -/
structure Base [Kraken.Labels] (X : Ctx) (m : MachineData) : Prop where
  words0 : Words0 X.c m
  zeta : WordsZ X.c m
  buf : FW X.c m 1064 6 ∧ FW X.c m 1072 X.P.tables.toNat ∧ FW X.c m 1728 X.P.tables.toNat
  inputs : FW X.c m 1760 (reg X.c.m0 .rsi).toNat
  four : ∀ j < 4, FW X.c m (896 + 8 * j) 4
  sign : ∀ j < 4, FW X.c m (1024 + 8 * j) (2 ^ 63)
  eight : ∀ j < 4, FW X.c m (1440 + 8 * j) 8
  tables : TablesAt m.dmem X.P.tables X.c.a X.P.bufs (fun _ ↦ 0) ((driver0 X.c.a).tables.take X.i)
  idx : FW X.c m 1088 X.i
  inp : FW X.c m 320 X.recd.toNat
  tau : FW X.c m 680 X.t.tau
  cols : FW X.c m 352 X.n

/-- **The state while a table is built**: `bl` are the blocks of its form so far. -/
structure Bld [Host] (X : Ctx) (σ' : RtState) (bl : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  body : Body X.c σ' X.lines (bl ++ X.P.tabs) X.c.a.ps.sponge [] X.pv st.data
  base : Base X st.data
  reach : Reaches X.s0 st

/-- **The run comes to `Q`, or an allocation was refused.** -/
def Goes [Host] (X : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop := Eventually (step1 Host.exe) (fun st' ↦ Q st' ∨ TableRefused X.k X.s0 st') st

/-- The `n` words from `p` are `f`. -/
def Ws (d : DataMem) (p : BitVec 64) (f : Nat → BitVec 64) (n : Nat) : Prop := ∀ w < n, ProverAsm.Runtime.WordAt d (off p (8 * w)) 8 (f w).toNat

/-- Word `w` of the records `l`, `K` words each: word `j` of `x` is `r x j`. -/
def recW {α : Type} [Inhabited α] (K : Nat) (r : α → Nat → BitVec 64) (l : List α) (w : Nat) : BitVec 64 := r (l.getD (w / K) default) (w % K)

/-- A limb of an element. -/
def limb (x : E) : Nat → BitVec 64
  | 0 => (F192.ofE x).c0
  | 1 => (F192.ofE x).c1
  | _ => (F192.ofE x).c2

/-- The words of a term of a linear form. -/
def linR (x : Nat × E) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 x.1
  | j + 1 => limb x.2 j

/-- The words of an edge. -/
def edgeR (x : Nat × Nat × E) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 x.1
  | 1 => BitVec.ofNat 64 x.2.1
  | j + 2 => limb x.2.2 j

/-- A number as one word. -/
def oneR (x : Nat) : Nat → BitVec 64 := fun _ ↦ BitVec.ofNat 64 x

/-- **A `Vec` in the frame at `o`**: its capacity and its address. -/
def HdrAt [Kraken.Labels] (X : Ctx) (m : MachineData) (o : Nat) (v : VecHdr) : Prop := FW X.c m o v.cap.toNat ∧ FW X.c m (o + 8) v.ptr.toNat

/-- The registers at a leaf. -/
def regsAt (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p ↦ decide (S.reg p.1 = some p.2)

/-- The words of the frame at a leaf. -/
def fwsAt (A : Cut2) (S : SState) (l : List (Nat × Sym)) : Bool := l.all fun p ↦ hasWord A S 0 (p.1 + 8) p.2

/-- The words of a region at a leaf. -/
def wordsAt (A : Cut2) (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p ↦ hasWord A S r p.1 p.2

end

public section

/-! ## Words -/

section
variable {d d' : DataMem} {p q : BitVec 64} {f g : Nat → BitVec 64} {n : Nat}

theorem Ws.congr (h : Ws d p f n) (e : ∀ w < n, g w = f w) : Ws d p g n := fun w hw ↦ by rw [e w hw]; exact h w hw

theorem Ws.le (h : Ws d p f n) {k : Nat} (hk : k ≤ n) : Ws d p f k := fun w hw ↦ h w (by omega)

theorem Ws.same (h : Ws d p f n) (hs : Same d d' p (8 * n)) : Ws d' p f n := fun w hw ↦ word_same (h w hw) (hs.part (8 * w) 8 (by omega))

theorem Ws.part (h : Ws d p f n) {a k : Nat} (hk : a + k ≤ n) : Ws d (off p (8 * a)) (fun w ↦ f (a + w)) k := fun w hw ↦ by
  rw [off_off, show 8 * a + 8 * w = 8 * (a + w) by omega]
  exact h (a + w) (by omega)

/-- **The words after a write of `K` of them at `t`.** -/
theorem Ws.put (h : Ws d p f n) {N t K : Nat} (hN : 8 * n ≤ N) (hs : ∀ i < N, (i < 8 * t ∨ 8 * t + 8 * K ≤ i) → d'.get? (off p i) = d.get? (off p i))
    (hn : ∀ j < K, ProverAsm.Runtime.WordAt d' (off p (8 * (t + j))) 8 (g (t + j)).toNat) (hg : ∀ w < n, (w < t ∨ t + K ≤ w) → g w = f w) {n' : Nat} (hn' : ∀ w < n', w < n ∨ t ≤ w ∧ w < t + K) : Ws d' p g n' := fun w hw ↦ by
  by_cases h1 : t ≤ w ∧ w < t + K
  · have := hn (w - t) (by omega)
    rwa [show t + (w - t) = w by omega] at this
  · have h2 := (hn' w hw).resolve_right h1
    rw [hg w h2 (by omega)]
    refine (h w h2).of_agree fun i hi ↦ ?_
    have := hs (8 * w + i) (by omega) (by omega)
    rwa [off, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **The words in another block**, from the bytes that a growth keeps. -/
theorem Ws.grown (h : Ws d p f n) {N : Nat} (hN : 8 * n ≤ N) (hb : BytesAt d' q (NativeRustcX64.bytesOf d p N)) : Ws d' q f n := fun w hw ↦ by
  refine ByteWord.word fun i hi ↦ ?_
  have hl : 8 * w + i < (NativeRustcX64.bytesOf d p N).length := by rw [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega
  have h1 := hb (8 * w + i) hl
  have h2 := (ByteWord.of (h w hw) rfl) i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
  rw [h1]
  have e : (NativeRustcX64.bytesOf d p N)[8 * w + i] = (d.get? (p + BitVec.ofNat 64 (8 * w + i))).getD 0 := by simp [NativeRustcX64.bytesOf]
  rw [e, h2]
  rfl

variable {α : Type} [Inhabited α] {K : Nat} {r : α → Nat → BitVec 64} {l : List α}

theorem recW_at {i j : Nat} (hi : i < l.length) (hj : j < K) : recW K r l (K * i + j) = r l[i] j := by
  unfold recW
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem Ws.get (h : Ws d p (recW K r l) (K * l.length)) {i j : Nat} (hi : i < l.length) (hj : j < K) : ProverAsm.Runtime.WordAt d (off p (8 * K * i + 8 * j)) 8 (r l[i] j).toNat := by
  have h1 : K * i + K ≤ K * l.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have := h (K * i + j) (by omega)
  rwa [recW_at hi hj, Nat.mul_add, ← Nat.mul_assoc] at this

theorem recW_div {w : Nat} (hw : w < K * l.length) : w / K < l.length := Nat.div_lt_of_lt_mul hw

theorem recW_append {l' : List α} {w : Nat} (hw : w < K * l.length) : recW K r (l ++ l') w = recW K r l w := by
  unfold recW
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (recW_div hw)]

/-- Words as records. -/
theorem Ws.of_get (h : ∀ i (hi : i < l.length), ∀ j < K, ProverAsm.Runtime.WordAt d (off p (8 * K * i + 8 * j)) 8 (r l[i] j).toNat) : Ws d p (recW K r l) (K * l.length) := fun w hw ↦ by
  have hi := recW_div hw
  have hK : 0 < K := Nat.pos_of_ne_zero fun e ↦ by rw [e, Nat.zero_mul] at hw; omega
  have := h (w / K) hi (w % K) (Nat.mod_lt _ hK)
  rw [← recW_at (r := r) hi (Nat.mod_lt _ hK), Nat.div_add_mod, Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod] at this
  exact this

/-- **One more record.** -/
theorem Ws.push (h : Ws d p (recW K r l) (K * l.length)) {x : α} {N : Nat} (hN : 8 * K * (l.length + 1) ≤ N) (hs : ∀ i < N, (i < 8 * K * l.length ∨ 8 * K * l.length + 8 * K ≤ i) → d'.get? (off p i) = d.get? (off p i))
    (hn : ∀ j < K, ProverAsm.Runtime.WordAt d' (off p (8 * K * l.length + 8 * j)) 8 (r x j).toNat) : Ws d' p (recW K r (l ++ [x])) (K * (l ++ [x]).length) := by
  rw [Nat.mul_assoc, Nat.mul_succ] at hN
  rw [Nat.mul_assoc] at hs hn
  refine h.put (N := N) (t := K * l.length) (K := K) (by omega) hs (fun j hj ↦ ?_) (fun w hw _ ↦ recW_append hw) fun w hw ↦ ?_
  · have e := recW_at (K := K) (r := r) (l := l ++ [x]) (i := l.length) (j := j) (by simp) hj
    rw [e, List.getElem_append_right (le_refl _), Nat.mul_add]
    simpa using hn j hj
  · rw [List.length_append, List.length_singleton, Nat.mul_succ] at hw
    omega

/-- **A record replaced.** -/
theorem Ws.set (h : Ws d p (recW K r l) (K * l.length)) {x : α} {N i : Nat} (hi : i < l.length) (hN : 8 * K * l.length ≤ N) (hs : ∀ j < N, (j < 8 * K * i ∨ 8 * K * i + 8 * K ≤ j) → d'.get? (off p j) = d.get? (off p j))
    (hn : ∀ j < K, ProverAsm.Runtime.WordAt d' (off p (8 * K * i + 8 * j)) 8 (r x j).toNat) : Ws d' p (recW K r (l.set i x)) (K * (l.set i x).length) := by
  have h1 : K * i + K ≤ K * l.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  rw [Nat.mul_assoc] at hN hs hn
  rw [List.length_set]
  refine h.put (N := N) (t := K * i) (K := K) (by omega) hs (fun j hj ↦ ?_) (fun w hw hx ↦ ?_) fun w hw ↦ .inl hw
  · rw [recW_at (by rw [List.length_set]; exact hi) hj, List.getElem_set_self, Nat.mul_add]
    exact hn j hj
  · unfold recW
    have : w / K ≠ i := fun e ↦ by
      have h2 := Nat.div_add_mod w K
      have h3 := Nat.mod_lt w (show 0 < K from Nat.pos_of_ne_zero fun e ↦ by rw [e, Nat.zero_mul] at hw; omega)
      rw [e] at h2
      omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm this)]

/-- The words of a linear form are the form. -/
theorem linAt_of_ws {l : Lin} (h : Ws d p (recW 4 linR l) (4 * l.length)) (hs : ∀ x ∈ l, x.1 < 2 ^ 64) : LinAt d p l := fun i hi ↦ by
  have k := fun j hj ↦ h.get (i := i) (j := j) hi hj
  have hx := hs _ (List.getElem_mem hi)
  refine ⟨usizeAt_of_wordAt (by have := k 0 (by decide); rwa [show (linR l[i] 0).toNat = l[i].1 from (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hx)] at this) hx, limbs_at (k 1 (by decide)) ?_ ?_⟩
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact k 2 (by decide)
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact k 3 (by decide)

end

/-! ## Regions -/

section
variable {p q : BitVec 64} {n n' : Nat}

theorem apart_sub (h : Apart p n q n') (hp : NoWrap p n) (hq : NoWrap q n') {a k a' k' : Nat} (h1 : a + k ≤ n) (h2 : a' + k' ≤ n') (h3 : 0 < k) (h4 : 0 < k') : Apart (off p a) k (off q a') k' := by
  unfold NoWrap at hp hq
  have e1 : (off p a).toNat = p.toNat + a := toNat_add_ofNat _ _ (by omega)
  have e2 : (off q a').toNat = q.toNat + a' := toNat_add_ofNat _ _ (by omega)
  unfold Apart at h ⊢
  omega

theorem apart_win (hp : NoWrap p n) {a k a' k' : Nat} (h1 : a + k ≤ n) (h2 : a' + k' ≤ n) (h3 : 0 < k) (h4 : 0 < k') (h : a + k ≤ a' ∨ a' + k' ≤ a) : Apart (off p a) k (off p a') k' := by
  unfold NoWrap at hp
  have e1 : (off p a).toNat = p.toNat + a := toNat_add_ofNat _ _ (by omega)
  have e2 : (off p a').toNat = p.toNat + a' := toNat_add_ofNat _ _ (by omega)
  unfold Apart
  omega

end

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {bl bl' : List (BitVec 64 × Nat)} {st st' : MachineState} {A : Cut2} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)} {m m' : MachineData} {L : List (Nat × Nat)}

theorem Base.stay {bs : List (BitVec 64 × Nat)} {W : List (BitVec 64 × Nat)} (h : Base X m) (s : StayW X.c W L bs m m') (hb : ∀ b ∈ X.P.tabs, b ∈ bs) (hi : X.i ≤ 6) (hc : clearAll L baseOs = true) : Base X m' := by
  have w := fun {o v : Nat} (ho : o ∈ baseOs) (h : FW X.c m o v) ↦ s.word hc ho h
  have mem : ∀ {o : Nat}, baseOs.contains o = true → o ∈ baseOs := fun h ↦ List.contains_iff_mem.mp h
  refine ⟨⟨w (mem rfl) h.words0.n, w (mem rfl) h.words0.ps, w (mem rfl) h.words0.out⟩, ⟨w (mem rfl) h.zeta.ptr, w (mem rfl) h.zeta.len⟩, ⟨w (mem rfl) h.buf.1, w (mem rfl) h.buf.2.1, w (mem rfl) h.buf.2.2⟩, w (mem rfl) h.inputs,
    fun j hj ↦ w ?_ (h.four j hj), fun j hj ↦ w ?_ (h.sign j hj), fun j hj ↦ w ?_ (h.eight j hj), tables_stay h.tables (by rw [List.length_take]; omega) s hb, w (mem rfl) h.idx, w (mem rfl) h.inp, w (mem rfl) h.tau, w (mem rfl) h.cols⟩
  all_goals interval_cases j <;> exact mem rfl

theorem Bld.kept (G : Good X) (B : Bld X σ' bl st) : KeptC X.c (depth X.c.m0) σ' X.lines (bl ++ X.P.tabs ++ X.pv.block 1) st.data := B.body.keptC G.H

/-- **The state across a step** that leaves the words and the other blocks. -/
theorem Bld.step (G : Good X) (B : Bld X σ' bl st) {bs : List (BitVec 64 × Nat)} (s : Stay X.c L bs st.data st'.data) (hk : KeptC X.c (depth X.c.m0) σ'' X.lines (bl' ++ X.P.tabs ++ X.pv.block 1) st'.data)
    (hb : ∀ b ∈ X.rest, b ∈ bs) (hr : Reaches X.s0 st') (hc : clearAll L baseOs = true := by decide +kernel) : Bld X σ'' bl' st' :=
  ⟨B.body.stay G.he G.H s hk fun b hx ↦ hb b (List.mem_append_right _ hx), B.base.stay s (fun b hx ↦ hb b (List.mem_append_left _ hx)) (by have := G.lt; omega) hc, hr⟩

theorem HdrAt.stay {o : Nat} {v : VecHdr} {bs : List (BitVec 64 × Nat)} (h : HdrAt X m o v) (s : Stay X.c L bs m m') (hc : clearAll L [o, o + 8] = true := by decide +kernel) : HdrAt X m' o v :=
  ⟨s.word hc (.head _) h.1, s.word hc (.tail _ (.head _)) h.2⟩

/-! ## At a leaf -/

section
variable {env : Env} {lf : Leaf} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}

theorem leaf_regs (hl : lf.Holds env k st') {l : List (Reg64 × Sym)} (h : regsAt lf.S l = true) : AllOf (fun p : Reg64 × Sym ↦ reg st'.data p.1 = p.2.eval env) l :=
  allOf_of_forall fun p hp ↦ hl.1.regs _ _ (of_decide_eq_true (List.all_eq_true.mp h p hp))

theorem leaf_fws (H : HomeC X.c) (hrs : A.regions g = frameReg X.c.m0 :: rs) (hl : lf.Holds (A.envAt k g d) k st') {l : List (Nat × Sym)} (h : fwsAt A lf.S l = true) :
    AllOf (fun p : Nat × Sym ↦ FW X.c st'.data p.1 (p.2.eval (A.envAt k g d)).toNat) l :=
  allOf_of_forall fun p hp ↦ tmpl_word (k := k) (st := ⟨d, 0⟩) H hrs hl (List.all_eq_true.mp h p hp)

theorem leaf_words (hl : lf.Holds (A.envAt k g d) k st') {r : Nat} {l : List (Nat × Sym)} (h : wordsAt A lf.S r l = true) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    AllOf (fun p : Nat × Sym ↦ ProverAsm.Runtime.WordAt st'.data.dmem (off b p.1) 8 (p.2.eval (A.envAt k g d)).toNat) l :=
  allOf_of_forall fun p hp ↦ leaf_word hl.1 (List.all_eq_true.mp h p hp) hb

end

/-- **A leaf that writes the frame alone.** -/
theorem quiet_leaf {own : List (BitVec 64 × Nat)} (G : Good X) (h : KeptC X.c (depth X.c.m0) σ' X.lines own st.data) (hbp : reg st.data .rbp = rspOf X.c.m0 - 8#64) (hrs : A.regions (gh X.c vs) = frameReg X.c.m0 :: rs)
    (hr : ∀ r ∈ rs, Seen X.c.S X.c.m0 st.data.dmem r) (hp : SepRo A.ro 1 rs) {lf : Leaf} (hl : lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st') {o f' : Nat} {lim : List (Nat × Nat)}
    (hq : QuietAt lf.S o lim = true) (ho : o + f' = depth X.c.m0 + 8) : KeptC X.c f' σ' X.lines own st'.data ∧ Stay X.c lim own st.data st'.data := by
  simp only [QuietAt, QuietLeaf, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨ok1, ok2, ok3⟩, ok4⟩ := hq
  have hlim : ∀ p ∈ (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨rfl, Nat.le_add_left _ _⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp ok3 r hr)⟩
  obtain ⟨h1, h2, h3⟩ := tmpl_leaf G.H h hrs hr hp hl ok1 ho ok2 (fun p hp ↦ .inl (hlim p hp))
  change FrSame X.c.m0 ((0, 0) :: frOf (lim.map _)) _ _ at h2
  rw [frOf_map] at h2
  replace h2 : FrSame X.c.m0 lim st.data.dmem st'.data.dmem := fun i hi hr ↦ h2 i hi fun r hm ↦ (List.mem_cons.mp hm).elim (fun e ↦ e ▸ .inr (Nat.zero_le _)) (hr r)
  exact ⟨h1, Stay.quiet G.H h ((tmpl_reg hl ok4).trans hbp.symm) h2 fun q hq ↦ h3 q hq fun p hp' hne ↦ absurd (hlim p hp').1 hne⟩

/-- **A walk of `Form::new`**, with any bounds: each leaf writes the frame alone, or also a window of a held block. -/
theorem form_walk_of {R : MachineState → Prop} {s1 : MachineState} {own : List (BitVec 64 × Nat)} (G : Good X) (h : KeptC X.c (depth X.c.m0) σ' X.lines own st.data) (hbp : reg st.data .rbp = rspOf X.c.m0 - 8#64)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh X.c vs) = frameReg X.c.m0 :: rs) (hr : AllOf (Seen X.c.S X.c.m0 st.data.dmem) rs)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (X.k + A.i)) {rg : List (Reg64 × Sym)} (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt X.k (gh X.c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt X.k (gh X.c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt X.k (gh X.c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt X.k (gh X.c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt X.k (gh X.c vs) st.data) = (A.envAt X.k (gh X.c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt X.k (gh X.c vs) st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt X.k (gh X.c vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt X.k (gh X.c vs) st.data) X.k) lv) (hs : Reaches s1 st)
    (cont : AllOf (fun lf ↦ ∃ o fl f', o + f' = depth X.c.m0 + 8 ∧
      ((QuietAt lf.S o fl = true ∧ ∀ st1, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches s1 st1 → KeptC X.c f' σ' X.lines own st1.data → Stay X.c fl own st.data st1.data → Eventually (step1 Host.exe) R st1) ∨
        ∃ r lo hi b a n, WinAt lf.S o fl (r, lo, hi) = true ∧ b ∈ own ∧ (A.regions (gh X.c vs))[r]? = some (off b.1 a, n) ∧ a + n ≤ b.2 ∧ hi ≤ n ∧
          ∀ st1, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches s1 st1 → KeptC X.c f' σ' X.lines own st1.data → (∀ bs, (∀ x ∈ bs, x ∈ own) → b ∉ bs → Stay X.c fl bs st.data st1.data) →
            (∀ i < b.2, (i < a + lo ∨ a + hi ≤ i) → st1.data.dmem.get? (off b.1 i) = st.data.dmem.get? (off b.1 i)) → Eventually (step1 Host.exe) R st1)) lv) : Eventually (step1 Host.exe) R st := by
  have hr' : ∀ r ∈ rs, Seen X.c.S X.c.m0 st.data.dmem r := fun r hm ↦ mem_of_allOf hr hm
  refine tmpl_walk G.H h G.hp hw hrs hr' hp hpc (fun p hm ↦ ?_) (fun w hm ↦ mem_of_allOf hwords hm) (fun p hm ↦ mem_of_allOf hlab hm) (fun p hm ↦ mem_of_allOf hal hm) hv hb hret hs
    (allOf_imp (fun lf hc ↦ ?_) lv cont)
  · rw [hA] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (h.rsp.trans G.H.gf0.symm).trans (frame_ptr G.H hrs 0).symm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hbp
    · exact mem_of_allOf hregs hm
  · obtain ⟨o, fl, f', ho, hc | ⟨r, lo, hi, b, a, n, hq, hbm, hreg, han, hin, hc⟩⟩ := hc
    · obtain ⟨hq, hc⟩ := hc
      intro st1 hl hr1
      obtain ⟨k1, s1⟩ := quiet_leaf G h hbp hrs hr' hp hl hq ho
      exact hc st1 hl hr1 k1 s1
    · intro st1 hl hr1
      obtain ⟨k1, s1, q1⟩ := win_leaf G.H h hbp hrs hr' hp hl hq ho hbm hreg han hin
      exact hc st1 hl hr1 k1 s1 q1

/-- **A walk of `Form::new`**: each leaf writes the frame alone, or also a window of a held block. -/
theorem form_walk {R : MachineState → Prop} {s1 : MachineState} {own : List (BitVec 64 × Nat)} (G : Good X) (h : KeptC X.c (depth X.c.m0) σ' X.lines own st.data) (hbp : reg st.data .rbp = rspOf X.c.m0 - 8#64)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh X.c vs) = frameReg X.c.m0 :: rs) (hr : AllOf (Seen X.c.S X.c.m0 st.data.dmem) rs)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (X.k + A.i)) {rg : List (Reg64 × Sym)} (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt X.k (gh X.c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt X.k (gh X.c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt X.k (gh X.c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt X.k (gh X.c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt X.k (gh X.c vs) st.data) = (A.envAt X.k (gh X.c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt X.k (gh X.c vs) st.data) p.2 (st.data.zmms.get512 p.1)) {bs : List (Nat × Nat)} (hb : A.bounds = frameBounds bs) (hbs : boundsOk bs = true)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt X.k (gh X.c vs) st.data) X.k) lv) (hs : Reaches s1 st)
    (cont : AllOf (fun lf ↦ ∃ o fl f', o + f' = depth X.c.m0 + 8 ∧
      ((QuietAt lf.S o fl = true ∧ ∀ st1, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches s1 st1 → KeptC X.c f' σ' X.lines own st1.data → Stay X.c fl own st.data st1.data → Eventually (step1 Host.exe) R st1) ∨
        ∃ r lo hi b a n, WinAt lf.S o fl (r, lo, hi) = true ∧ b ∈ own ∧ (A.regions (gh X.c vs))[r]? = some (off b.1 a, n) ∧ a + n ≤ b.2 ∧ hi ≤ n ∧
          ∀ st1, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches s1 st1 → KeptC X.c f' σ' X.lines own st1.data → (∀ bs, (∀ x ∈ bs, x ∈ own) → b ∉ bs → Stay X.c fl bs st.data st1.data) →
            (∀ i < b.2, (i < a + lo ∨ a + hi ≤ i) → st1.data.dmem.get? (off b.1 i) = st.data.dmem.get? (off b.1 i)) → Eventually (step1 Host.exe) R st1)) lv) : Eventually (step1 Host.exe) R st :=
  form_walk_of G h hbp hw hrs hr hp hpc hA hregs hwords hlab hal hv (hb ▸ frame_bounds G.H hrs hbs) hret hs cont

/-- A window of a held block, as a region of a template. -/
theorem win_seen {own : List (BitVec 64 × Nat)} {f : Nat} (G : Good X) (h : KeptC X.c f σ' X.lines own m) {b : BitVec 64 × Nat} (hb : b ∈ own) {a n : Nat} (ha : a + n ≤ b.2) (h0 : 0 < n) :
    Seen X.c.S X.c.m0 m.dmem (off b.1 a, n) := (own_seen G.H h hb).part ha h0

end

end

#guard_axioms Bld.step
#guard_axioms form_walk
#guard_axioms Ws.push
#guard_axioms Ws.set
#guard_axioms linAt_of_ws

end ProverAsm.Bus.X64.Table.Prove.Form
