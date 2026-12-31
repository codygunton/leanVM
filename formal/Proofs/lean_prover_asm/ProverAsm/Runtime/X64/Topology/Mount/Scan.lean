module

public import ProverAsm.Runtime.X64.Topology.Mount.Lines
public import ProverAsm.Runtime.X64.Topology.Mount.ScanWalks
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import ProverAsm.Runtime.X64.Topology.Str.Kit
public import ProverAsm.Runtime.X64.Topology.Str.Swar
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# The searches of `find_mountpoint` for one byte

`byte_loop` is a loop that compares one byte per round, whatever its registers: its walk is given, and `loopShape`
checks that the walk is of that form. `vec_loop` is the loop that tests 16 bytes at once. Both speak of a text `T` at
`b`, and end at the first byte `x` from `a` on, or say that there is none before `e`. `nl_scan` and `sp_scan` are the
two inlined searches made of them.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The byte in region `0` is `x`. -/
def byteC (x : Nat) : SBool := .cmp .eq .W8 (.load 0 0 1) (.lit x)

/-- The counter `I` has reached `N`. -/
def endC (I N : Reg64) : SBool := .not (.cmp .eq .W64 (.reg N) (.bin .add .W64 (.reg I) (.lit 1)))

/-- **The walk of a loop over the bytes at `A + I`**, `I` up to `N`: to `f` at a byte `x`, around at `i`, to `g` at the
end. -/
def loopShape (A I N : Reg64) (x i f g : Nat) (lv : List Leaf) : Bool :=
  roOk lv && (lv.all fun lf ↦ keepsR [I] lf.S) && !([I].contains A) && !([I].contains N) && match lv with
    | [l1, l2, l3] =>
      decide (l1.conds = [(byteC x, true)] ∧ l1.stop = .at f ∧ l1.S.reg I = some (.reg I) ∧
        l2.conds = [(endC I N, true), (byteC x, false)] ∧ l2.stop = .at i ∧
        l2.S.reg I = some (.bin .add .W64 (.reg I) (.lit 1)) ∧
        l3.conds = [(endC I N, false), (byteC x, false)] ∧ l3.stop = .at g)
    | _ => false

/-- One word of the test of 16 bytes: the bytes at `o`. -/
def vecW (o : Nat) : Sym :=
  .bin .or .W64 (.bin .add .W64 (.bin .xor .W64 (.load 0 o 8) (.load 1 o 8)) (.load 3 o 8))
    (.bin .xor .W64 (.load 0 o 8) (.load 2 o 8))

/-- The test of 16 bytes: one may be the byte looked for. -/
def vecC : SBool :=
  .not (.cmp .eq .W64 (.bin .and .W64 (vecW 8) (.bin .and .W64 (vecW 0) (.lit 9259542123273814144)))
    (.lit 9259542123273814144))

/-- Fewer than 16 bytes are left. -/
def fewC (I L : Reg64) : SBool :=
  .and (.not (.cmp .ult .W64 (.bin .add .W64 (.lit 16) (.reg I)) (.reg L)))
    (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg I)) (.reg L)))

/-- **The walk of a loop over 16 bytes at `A + I`**, `I` up to `L`: around at `i`, else to `g`. -/
def vecShape (cl : List Reg64) (A I L : Reg64) (i g : Nat) (lv : List Leaf) : Bool :=
  roOk lv && (lv.all fun lf ↦ keepsR cl lf.S) && !(cl.contains A) && !(cl.contains L) && match lv with
    | [l1, l2, l3] =>
      decide (l1.conds = [(vecC, true)] ∧ l1.stop = .at g ∧ l1.S.reg I = some (.reg I) ∧
        l2.conds = [(fewC I L, true), (vecC, false)] ∧ l2.stop = .at g ∧
        l2.S.reg I = some (.bin .add .W64 (.lit 16) (.reg I)) ∧
        l3.conds = [(fewC I L, false), (vecC, false)] ∧ l3.stop = .at i ∧
        l3.S.reg I = some (.bin .add .W64 (.lit 16) (.reg I)))
    | _ => false

/-- **The text `T` at `b`.** -/
def TextAt (d : DataMem) (b : BitVec 64) (T : List UInt8) : Prop := BytesAt d b T ∧ NoWrap b T.length

/-- A constant of two words. -/
def VecK (d : DataMem) (a u v : BitVec 64) : Prop :=
  Rd d a 16 ∧ WordAt d a 8 u.toNat ∧ WordAt d (a + BitVec.ofNat 64 8) 8 v.toNat

/-- The bytes `1, 1, …, 1`. -/
def ones : BitVec 64 := BitVec.ofNat 64 72340172838076673

/-- **The constants of the search for `x`** at the labels `l0`, `l1`, `l2`. -/
def VecKs [Kraken.Labels] (d : DataMem) (l0 l1 l2 : Label) (x : Nat) : Prop :=
  VecK d (Kraken.label! l0).toBitVec (~~~(splat x)) (~~~(splat x)) ∧
    VecK d (Kraken.label! l1).toBitVec 0#64 (splat x) ∧ VecK d (Kraken.label! l2).toBitVec ones ones

end

public section

/-! ## Numbers and texts -/

theorem ofNat_add' (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem ofNat_sub' {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [ofNat_add', Nat.sub_add_cancel h]
  rw [h1, BitVec.add_sub_cancel]

theorem ofNat_inj' {a b : Nat} (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [nlit ha, nlit hb] at this

section
variable {d : DataMem} {b : BitVec 64} {T : List UInt8} {i a n : Nat}

theorem TextAt.lt (h : TextAt d b T) : T.length ≤ 2 ^ 64 := by
  have := h.2
  unfold NoWrap at this
  omega

/-- A text of one byte or more at an address other than `0` is shorter than the address space. -/
theorem TextAt.get (h : TextAt d b T) (hi : i < T.length) : d.get? (b + BitVec.ofNat 64 i) = T[i]? := by
  rw [h.1 i hi, List.getElem?_eq_getElem hi]

theorem TextAt.rd (h : TextAt d b T) : Rd d b T.length := ⟨fun i hi ↦ by rw [h.1 i hi]; rfl, h.2⟩

theorem TextAt.piece (h : TextAt d b T) (hi : a + n ≤ T.length) (hn : 0 < n) : Rd d (b + BitVec.ofNat 64 a) n :=
  h.rd.sub hi (by have := h.lt; omega)

theorem TextAt.of_mem {d' : DataMem} (h : TextAt d b T) (hd : d' = d) : TextAt d' b T := hd ▸ h

end

theorem Free.snoc {l : List UInt8} {x : UInt8} {a e : Nat} (h : Free l x a e) (he : l[e]? ≠ some x) :
    Free l x a (e + 1) := fun i h1 h2 ↦ by
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
  · exact h i h1 h3
  · exact he

theorem Free.append {l : List UInt8} {x : UInt8} {a s e : Nat} (h : Free l x a s) (h' : Free l x s e) :
    Free l x a e := fun i h1 h2 ↦ by
  by_cases h3 : i < s
  · exact h i h1 h3
  · exact h' i (by omega) h2

theorem Free.nil {l : List UInt8} {x : UInt8} {a : Nat} : Free l x a a := fun _ h1 h2 ↦ absurd h1 (Nat.not_le.mpr h2)

/-! ## One byte per round -/

section
variable [Kraken.Labels] {env : Env} {x : Nat}

theorem byteC_t (h : (byteC x).eval env = true) (hm : (env.mem0.get? (env.base 0 + BitVec.ofNat 64 0)).isSome) :
    env.mem0.get? (env.base 0 + BitVec.ofNat 64 0) = some (UInt8.ofNat x) :=
  byte_found hm (by
    show (!(byteC x).eval env) = false
    rw [h]
    rfl)

theorem byteC_f (h : (byteC x).eval env = false) (hx : x < 256) :
    env.mem0.get? (env.base 0 + BitVec.ofNat 64 0) ≠ some (UInt8.ofNat x) := fun hb ↦ by
  have e : env.load 0 0 1 = BitVec.ofNat 64 x := by
    rw [load1, hb, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx]
  have h1 : CmpOp.apply .eq .W8 (env.load 0 0 1) (BitVec.ofNat 64 x) = false := h
  rw [e] at h1
  simp [CmpOp.apply] at h1

end

section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A loop that compares one byte per round** of the text `T` at `b`, from `a + j` to `e`. -/
theorem byte_loop (hp : NativeRustcX64.Placed code k) {A I N : Reg64} {x i f g : Nat} {lv : List Leaf}
    (hw : run code jt cuts i (roS [1] [] [] [(.bin .add .W64 (.reg A) (.reg I), 0, 0)] []) = some lv)
    (hs : loopShape A I N x i f g lv = true) (hx : x < 256) {b : BitVec 64} {T : List UInt8} {a e : Nat}
    (he : e ≤ T.length ∧ T.length < 2 ^ 64) {Q : MachineState → Prop} :
    ∀ (j : Nat) (st : MachineState), TextAt st.data.dmem b T → reg st.data A = b + BitVec.ofNat 64 a →
      reg st.data I = BitVec.ofNat 64 j → reg st.data N = BitVec.ofNat 64 (e - a) → a + j < e →
      Free T (UInt8.ofNat x) a (a + j) → st.pc = Host.addrOf (k + i) →
      (∀ st' m, st'.pc = Host.addrOf (k + f) → Kp [I] st.data st'.data → a + m < e →
        reg st'.data I = BitVec.ofNat 64 m → T[a + m]? = some (UInt8.ofNat x) →
        Free T (UInt8.ofNat x) a (a + m) → Eventually (step1 Host.exe) Q st') →
      (∀ st', st'.pc = Host.addrOf (k + g) → Kp [I] st.data st'.data → Free T (UInt8.ofNat x) a e →
        Eventually (step1 Host.exe) Q st') → Eventually (step1 Host.exe) Q st := by
  obtain ⟨he, hlt⟩ := he
  unfold loopShape at hs
  split at hs
  rotate_left
  · simp at hs
  rename_i l1 l2 l3
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨⟨hro, hk⟩, hA⟩, hN⟩, c1, s1, r1, c2, s2, r2, c3, s3⟩ := hs
  intro j
  obtain ⟨c, hc⟩ : ∃ c, c = e - (a + j) := ⟨_, rfl⟩
  induction c using Nat.strongRecOn generalizing j with
  | ind c ih =>
  intro st hT h1 h2 h3 hj hfree hpc found none
  have hlt := hT.lt
  have hadr : reg st.data A + reg st.data I = b + BitVec.ofNat 64 (a + j) := by
    rw [h1, h2, BitVec.add_assoc, ofNat_add']
  have hrd := hT.piece (a := a + j) (n := 1) (by omega) (by decide)
  have hget := hT.get (i := a + j) (by omega)
  have hb0 : (roE st.data [(b + BitVec.ofNat 64 (a + j), 1)]).base 0 + BitVec.ofNat 64 0 =
      b + BitVec.ofNat 64 (a + j) := BitVec.add_zero _
  have hinc : (Sym.bin .add .W64 (.reg I) (.lit 1)).eval (roE st.data [(b + BitVec.ofNat 64 (a + j), 1)]) =
      BitVec.ofNat 64 (j + 1) := by
    rw [add64]
    show reg st.data I + BitVec.ofNat 64 1 = _
    rw [h2, ofNat_add']
  have hne : (byteC x).eval (roE st.data [(b + BitVec.ofNat 64 (a + j), 1)]) = false →
      T[a + j]? ≠ some (UInt8.ofNat x) := fun h ↦ by
    have := byteC_f h hx
    rw [hb0] at this
    rw [← hget]
    exact this
  refine PerfCores.ro_walk hp hw hro [I] hk hpc [(b + BitVec.ofNat 64 (a + j), 1)] ⟨rfl, trivial⟩ rfl ⟨hrd, trivial⟩
    trivial trivial ⟨alias0 (add64.trans hadr), trivial⟩
    ⟨fun st' hr hc' hs' hk' ↦ ?_, fun st' hr hc' hs' hk' ↦ ?_, fun st' hr hc' hs' hk' ↦ ?_, trivial⟩
  · rw [c1] at hc'
    rw [s1] at hs'
    refine found st' j hs' hk' hj ((hr I _ r1).trans h2) ?_ hfree
    have := byteC_t hc'.1 (by rw [hb0]; have := hrd.1 0 (by decide); rwa [BitVec.add_zero] at this)
    rw [hb0] at this
    rw [← hget]
    exact this
  · rw [c2] at hc'
    rw [s2] at hs'
    have h4 : (Sym.reg N).eval _ ≠ _ := of_ne (of_not_t hc'.1)
    rw [hinc] at h4
    have h5 : BitVec.ofNat 64 (e - a) ≠ BitVec.ofNat 64 (j + 1) := fun h ↦ h4 (h3.trans h)
    have h6 : j + 1 ≠ e - a := fun h ↦ h5 (by rw [h])
    exact ih (e - (a + (j + 1))) (by omega) (j + 1) rfl st' (hT.of_mem hk'.mem) ((hk'.regs A hA).trans h1)
      ((hr I _ r2).trans hinc) ((hk'.regs N hN).trans h3) (by omega) (hfree.snoc (hne hc'.2.1)) hs'
      (fun st2 m p1 p2 ↦ found st2 m p1 (hk'.trans p2)) fun st2 p1 p2 ↦ none st2 p1 (hk'.trans p2)
  · rw [c3] at hc'
    rw [s3] at hs'
    have h4 : (Sym.reg N).eval _ = _ := of_eq (of_not_f hc'.1)
    rw [hinc] at h4
    have h5 : BitVec.ofNat 64 (e - a) = BitVec.ofNat 64 (j + 1) := h3.symm.trans h4
    have h6 : e - a = j + 1 := ofNat_inj' h5 (by omega) (by omega)
    refine none st' hs' hk' ?_
    have := hfree.snoc (hne hc'.2.1)
    rwa [show a + j + 1 = e by omega] at this

end

/-! ## 16 bytes per round -/

/-- **The code's word test is `Str/Swar.lean`'s.** -/
theorem swar_conv {w s t : BitVec 64} (hs : s &&& swarM = 0#64) (ht : t = s ∨ t = 0#64) :
    (((w ^^^ ~~~s) + ones) ||| (w ^^^ t)) &&& swarM = ((swarK - (s ^^^ w)) ||| (s ^^^ w)) &&& swarM := by
  have e1 : w ^^^ ~~~s = ~~~(s ^^^ w) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases w.getLsbD i <;> cases s.getLsbD i <;> rfl
  have e2 : (w ^^^ ~~~s) + ones = swarK - (s ^^^ w) := by
    rw [e1, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, show ones = swarK + 1#64 by decide +kernel]
    generalize ~~~(s ^^^ w) = y
    rw [← BitVec.add_assoc, BitVec.add_comm y, BitVec.add_assoc]
  rw [e2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun y ↦ y.getLsbD i) hs
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h1
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  rcases ht with rfl | rfl
  · cases (swarK - (t ^^^ w)).getLsbD i <;> cases w.getLsbD i <;> cases t.getLsbD i <;> cases swarM.getLsbD i <;> rfl
  · simp only [BitVec.getLsbD_zero]
    revert h1
    cases (swarK - (s ^^^ w)).getLsbD i <;> cases w.getLsbD i <;> cases s.getLsbD i <;> cases swarM.getLsbD i <;> simp

section
variable [Kraken.Labels] {env : Env} {x : Nat}

/-- **16 bytes that pass the test**: none is `x`. -/
theorem vecC_f (h : vecC.eval env = false) (hx : x < 128) (k10 : env.load 1 0 8 = ~~~(splat x))
    (k18 : env.load 1 8 8 = ~~~(splat x)) (k20 : env.load 2 0 8 = 0#64) (k28 : env.load 2 8 8 = splat x)
    (k30 : env.load 3 0 8 = ones) (k38 : env.load 3 8 8 = ones) {j : Nat} (hj : j < 16) :
    env.mem0.get? (env.base 0 + BitVec.ofNat 64 j) ≠ some (UInt8.ofNat x) := fun hb ↦ by
  have hs : splat x &&& swarM = 0#64 := by
    have h : ∀ x < 128, splat x &&& swarM = 0#64 := by decide +kernel
    exact h x hx
  have ew : ∀ o, (vecW o).eval env =
      ((env.load 0 o 8 ^^^ env.load 1 o 8) + env.load 3 o 8) ||| (env.load 0 o 8 ^^^ env.load 2 o 8) := fun o ↦ by
    simp only [vecW, Sym.eval, BinOp.apply, low_W64, ext_W64]
  have h1 : (Sym.bin .and .W64 (vecW 8) (.bin .and .W64 (vecW 0) (.lit 9259542123273814144))).eval env = swarM :=
    of_eq (of_not_f h)
  rw [ev_and, ev_and, ew, ew] at h1
  obtain ⟨h2, h3⟩ := both_words (m := swarM) h1
  rw [k18, k28, k38, swar_conv hs (.inl rfl)] at h2
  rw [k10, k20, k30, swar_conv hs (.inr rfl)] at h3
  have hn : ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 j)).getD 0).toNat ≠ x := by
    by_cases hj' : j < 8
    · have := word_free (by omega) h3 hj'
      rwa [Nat.zero_add] at this
    · have := word_free (by omega) h2 (j := j - 8) (by omega)
      rwa [show 8 + (j - 8) = j by omega] at this
  rw [hb, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hn
  exact hn rfl

end

section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A loop that tests 16 bytes per round** of the text `T` at `b`, from `a + j` on, while 16 are left before `e`. -/
theorem vec_loop (hp : NativeRustcX64.Placed code k) {cl : List Reg64} {A I L : Reg64} {x i g : Nat} {l0 l1 l2 : Label}
    {lv : List Leaf} (hw : run code jt cuts i (roS [16, 16, 16, 16] [(l0, 1), (l1, 2), (l2, 3)] []
      [(.bin .add .W64 (.reg A) (.reg I), 0, 0)] []) = some lv)
    (hs : vecShape cl A I L i g lv = true) (hx : x < 128) {b : BitVec 64} {T : List UInt8} {a e : Nat}
    (he : e ≤ T.length ∧ T.length < 2 ^ 64) (h16 : a + 16 ≤ e) {Q : MachineState → Prop} :
    ∀ (j : Nat) (st : MachineState), TextAt st.data.dmem b T → VecKs st.data.dmem l0 l1 l2 x →
      reg st.data A = b + BitVec.ofNat 64 a →
      reg st.data I = BitVec.ofNat 64 j → reg st.data L = BitVec.ofNat 64 (e - a - 16) → a + j + 16 ≤ e →
      Free T (UInt8.ofNat x) a (a + j) → st.pc = Host.addrOf (k + i) →
      (∀ st' m, st'.pc = Host.addrOf (k + g) → Kp cl st.data st'.data → a + m ≤ e →
        reg st'.data I = BitVec.ofNat 64 m → Free T (UInt8.ofNat x) a (a + m) →
        Eventually (step1 Host.exe) Q st') → Eventually (step1 Host.exe) Q st := by
  obtain ⟨he, hlt⟩ := he
  unfold vecShape at hs
  split at hs
  rotate_left
  · simp at hs
  rename_i f1 f2 f3
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨⟨hro, hk⟩, hA⟩, hL⟩, c1, s1, r1, c2, s2, r2, c3, s3, r3⟩ := hs
  intro j
  obtain ⟨c, hc⟩ : ∃ c, c = e - (a + j) := ⟨_, rfl⟩
  induction c using Nat.strongRecOn generalizing j with
  | ind c ih =>
  intro st hT hK h1 h2 h3 hj hfree hpc out
  have hlt := hT.lt
  obtain ⟨⟨kr0, k0, k0'⟩, ⟨kr1, k1, k1'⟩, kr2, k2, k2'⟩ := hK
  have hadr : reg st.data A + reg st.data I = b + BitVec.ofNat 64 (a + j) := by
    rw [h1, h2, BitVec.add_assoc, ofNat_add']
  have hrd := hT.piece (a := a + j) (n := 16) (by omega) (by decide)
  obtain ⟨rg, hrg⟩ : ∃ rg, rg = [(b + BitVec.ofNat 64 (a + j), 16), ((Kraken.label! l0).toBitVec, 16),
    ((Kraken.label! l1).toBitVec, 16), ((Kraken.label! l2).toBitVec, 16)] := ⟨_, rfl⟩
  have ld : ∀ {r o : Nat} {p v : BitVec 64}, (roE st.data rg).base r + BitVec.ofNat 64 o = p →
      WordAt st.data.dmem p 8 v.toNat → (roE st.data rg).load r o 8 = v := fun hp hv ↦
    (Hrk.load_word hp hv).trans (ofNat_self _)
  have hpass : vecC.eval (roE st.data rg) = false → Free T (UInt8.ofNat x) (a + j) (a + (j + 16)) := fun h i' h4 h5 ↦ by
    have := vecC_f h hx (ld (by rw [hrg]; exact BitVec.add_zero _) k0) (ld (by rw [hrg]; rfl) k0')
      (ld (by rw [hrg]; exact BitVec.add_zero _) k1) (ld (by rw [hrg]; rfl) k1')
      (ld (by rw [hrg]; exact BitVec.add_zero _) k2) (ld (by rw [hrg]; rfl) k2') (j := i' - (a + j)) (by omega)
    rw [← hT.get (by omega)]
    rw [hrg] at this
    have hb : b + BitVec.ofNat 64 (a + j) + BitVec.ofNat 64 (i' - (a + j)) = b + BitVec.ofNat 64 i' := by
      rw [BitVec.add_assoc, ofNat_add', show a + j + (i' - (a + j)) = i' by omega]
    rw [← hb]
    exact this
  have hinc : (Sym.bin .add .W64 (.lit 16) (.reg I)).eval (roE st.data rg) = BitVec.ofNat 64 (j + 16) := by
    rw [add64]
    show BitVec.ofNat 64 16 + reg st.data I = _
    rw [h2, ofNat_add', Nat.add_comm]
  have hfew : (fewC I L).eval (roE st.data rg) = decide (e - a - 16 < j + 16) := by
    rw [fewC, above64, hinc, show (Sym.reg L).eval (roE st.data rg) = _ from h3, nlit (by omega), nlit (by omega)]
  have hz : RegionsOk [16, 16, 16, 16] rg := by rw [hrg]; exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  refine PerfCores.ro_walk hp hw hro cl hk hpc rg hz (by rw [hrg]; rfl)
      (by rw [hrg]; exact ⟨hrd, kr0, kr1, kr2, trivial⟩)
    (by rw [hrg]; exact ⟨rfl, rfl, rfl, trivial⟩) trivial
    ⟨alias0 (add64.trans (hadr.trans (by rw [hrg]; rfl))), trivial⟩
    ⟨fun st' hr hc' hs' hk' ↦ ?_, fun st' hr hc' hs' hk' ↦ ?_, fun st' hr hc' hs' hk' ↦ ?_, trivial⟩
  · rw [s1] at hs'
    exact out st' j hs' hk' (by omega) ((hr I _ r1).trans h2) hfree
  · rw [c2] at hc'
    rw [s2] at hs'
    exact out st' (j + 16) hs' hk' (by omega) ((hr I _ r2).trans hinc) (hfree.append (hpass hc'.2.1))
  · rw [c3] at hc'
    rw [s3] at hs'
    have h4 := of_decide_eq_false (hfew.symm.trans hc'.1)
    exact ih (e - (a + (j + 16))) (by omega) (j + 16) rfl st' (hT.of_mem hk'.mem)
      (by rw [hk'.mem]; exact ⟨⟨kr0, k0, k0'⟩, ⟨kr1, k1, k1'⟩, kr2, k2, k2'⟩) ((hk'.regs A hA).trans h1)
      ((hr I _ r3).trans hinc) ((hk'.regs L hL).trans h3) (by omega) (hfree.append (hpass hc'.2.1)) hs'
      fun st2 m p1 p2 ↦ out st2 m p1 (hk'.trans p2)

end

/-! ## The search for a line feed -/

section
variable [Host] {k : Nat} {b : BitVec 64} {T : List UInt8} {st : MachineState} {Q : MachineState → Prop}

/-- The registers of the search for a line feed. -/
@[expose] def nlCl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi]

/-- `ja` taken. -/
theorem gt_of_above {env : Env} {x y : Sym} {m n : Nat}
    (h : (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval env = true)
    (hx : x.eval env = BitVec.ofNat 64 m) (hy : y.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    n < m := by
  have h1 := of_decide_eq_true (above64.symm.trans h)
  rwa [hx, hy, nlit hm, nlit hn] at h1

/-- `ja` not taken. -/
theorem le_of_above {env : Env} {x y : Sym} {m n : Nat}
    (h : (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval env = false)
    (hx : x.eval env = BitVec.ofNat 64 m) (hy : y.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    m ≤ n := by
  have h1 := of_decide_eq_false (above64.symm.trans h)
  rw [hx, hy, nlit hm, nlit hn] at h1
  omega

omit [Host] in
theorem num16 {n : Nat} (h : 16 ≤ n) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551600 = BitVec.ofNat 64 (n - 16) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 16) + BitVec.ofNat 64 16 := by
    rw [ofNat_add', Nat.sub_add_cancel h]
  rw [h1, BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 18446744073709551600 = 0#64 by decide +kernel,
    BitVec.add_zero]

/-- The rest, byte by byte. -/
theorem nl242 (hp : NativeRustcX64.Placed code k) (hT : TextAt st.data.dmem b T) (hlt : T.length < 2 ^ 64)
    (h13 : reg st.data .r13 = b) (h15 : reg st.data .r15 = BitVec.ofNat 64 T.length) {e : Nat} (he : e ≤ T.length)
    (hax : reg st.data .rax = BitVec.ofNat 64 e) (hf : Free T 10 0 e) (hpc : st.pc = Host.addrOf (k + 242))
    (found : ∀ st' m, st'.pc = Host.addrOf (k + 260) → Kp nlCl st.data st'.data → m < T.length →
      reg st'.data .rcx = BitVec.ofNat 64 m → T[m]? = some 10 → Free T 10 0 m → Eventually (step1 Host.exe) Q st')
    (none : ∀ st', st'.pc = Host.addrOf (k + 255) → Kp nlCl st.data st'.data → Free T 10 0 T.length →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine PerfCores.ro_walk hp s242 (by decide +kernel) nlCl (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩
  · have h1 : reg st.data .r15 = reg st.data .rax := of_eq hc.1
    rw [h15, hax] at h1
    have h2 := ofNat_inj' h1 hlt (by omega)
    exact none st' hs hk (h2 ▸ hf)
  · have h1 : reg st.data .r15 ≠ reg st.data .rax := of_ne hc.1
    rw [h15, hax] at h1
    have h2 : T.length ≠ e := fun h ↦ h1 (by rw [h])
    have hsi : reg st'.data .rsi = b + BitVec.ofNat 64 e := by
      refine (hr .rsi _ rfl).trans (add64.trans ?_)
      show reg st.data .rax + reg st.data .r13 = _
      rw [hax, h13, BitVec.add_comm]
    have hdx : reg st'.data .rdx = BitVec.ofNat 64 (T.length - e) := by
      refine (hr .rdx _ rfl).trans (sub64.trans ?_)
      show reg st.data .r15 - reg st.data .rax = _
      rw [h15, hax, ofNat_sub' he]
    refine byte_loop hp s249 (A := .rsi) (I := .rcx) (N := .rdx) (x := 10) (f := 258) (g := 255) (by decide +kernel)
      (by decide) (a := e) ⟨Nat.le_refl T.length, by omega⟩ 0 st' (hT.of_mem hk.mem) hsi (hr .rcx _ rfl) hdx (by omega)
          Free.nil
      hs (fun st2 m p1 p2 p3 p4 p5 p6 ↦ ?_) fun st2 p1 p2 p3 ↦
        none st2 p1 (hk.trans (p2.widen (by decide +kernel))) (hf.append p3)
    have hk2 : Kp nlCl st.data st2.data := hk.trans (p2.widen (by decide +kernel))
    refine PerfCores.ro_walk hp s258 (by decide +kernel) nlCl (by decide +kernel) p1 [] trivial rfl trivial trivial
      trivial trivial ⟨fun st3 hr3 _ hs3 hk3 ↦ ?_, trivial⟩
    refine found st3 (e + m) hs3 (hk2.trans hk3) p3 ?_ p5 (hf.append p6)
    refine (hr3 .rcx _ rfl).trans (add64.trans ?_)
    show reg st2.data .rax + reg st2.data .rcx = _
    rw [p4, p2.regs .rax rfl, show reg st'.data .rax = reg st.data .rax from hr .rax _ rfl, hax, ofNat_add']

/-- The 16-byte loop, and the rest. -/
theorem nl227 (hp : NativeRustcX64.Placed code k) (hT : TextAt st.data.dmem b T) (hlt : T.length < 2 ^ 64)
    (hK : VecKs st.data.dmem ".LCPI1115_0" ".LCPI1115_1" ".LCPI1115_2" 10)
    (h13 : reg st.data .r13 = b) (h15 : reg st.data .r15 = BitVec.ofNat 64 T.length) {e : Nat} (he : e + 16 ≤ T.length)
    (hax : reg st.data .rax = BitVec.ofNat 64 e) (hcx : reg st.data .rcx = BitVec.ofNat 64 (T.length - 16))
    (hf : Free T 10 0 e) (hpc : st.pc = Host.addrOf (k + 227))
    (found : ∀ st' m, st'.pc = Host.addrOf (k + 260) → Kp nlCl st.data st'.data → m < T.length →
      reg st'.data .rcx = BitVec.ofNat 64 m → T[m]? = some 10 → Free T 10 0 m → Eventually (step1 Host.exe) Q st')
    (none : ∀ st', st'.pc = Host.addrOf (k + 255) → Kp nlCl st.data st'.data → Free T 10 0 T.length →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine vec_loop hp s227 (cl := [.rax, .rdx, .rsi, .rdi]) (A := .r13) (I := .rax) (L := .rcx) (x := 10) (g := 242)
    (by decide +kernel) (by decide) (a := 0) ⟨Nat.le_refl T.length, by omega⟩ (by omega) e st hT hK
    (h13.trans (BitVec.add_zero _).symm) hax (by rw [hcx, Nat.sub_zero]) (by omega) (by rwa [Nat.zero_add]) hpc
    fun st' m p1 p2 p3 p4 p5 ↦ ?_
  have hk : Kp nlCl st.data st'.data := p2.widen (by decide +kernel)
  rw [Nat.zero_add] at p3 p5
  exact nl242 hp (hT.of_mem p2.mem) hlt ((p2.regs .r13 rfl).trans h13) ((p2.regs .r15 rfl).trans h15) p3 p4 p5 p1
    (fun st2 m q1 q2 ↦ found st2 m q1 (hk.trans q2)) fun st2 q1 q2 ↦ none st2 q1 (hk.trans q2)

/-- **The search for a line feed** in the text `T` at R13, from one of the three places where it starts: to `260` with
its offset in RCX, or to `255`. -/
theorem nl_scan (hp : NativeRustcX64.Placed code k) (hT : TextAt st.data.dmem b T) (hlt : T.length < 2 ^ 64)
    (hK : VecKs st.data.dmem ".LCPI1115_0" ".LCPI1115_1" ".LCPI1115_2" 10) (h13 : reg st.data .r13 = b)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 T.length)
    (hs : (0 < T.length ∧ reg st.data .rcx = 0#64 ∧ st.pc = Host.addrOf (k + 192)) ∨
      (16 ≤ T.length ∧ ∃ e, 0 < e ∧ e ≤ 16 ∧ reg st.data .rax = BitVec.ofNat 64 e ∧ reg st.data .rcx = 0#64 ∧
        st.pc = Host.addrOf (k + 211)) ∨
      (16 ≤ T.length ∧ reg st.data .rax = 0#64 ∧ reg st.data .rcx = BitVec.ofNat 64 (T.length - 16) ∧
        st.pc = Host.addrOf (k + 227)))
    (found : ∀ st' m, st'.pc = Host.addrOf (k + 260) → Kp nlCl st.data st'.data → m < T.length →
      reg st'.data .rcx = BitVec.ofNat 64 m → T[m]? = some 10 → Free T 10 0 m → Eventually (step1 Host.exe) Q st')
    (none : ∀ st', st'.pc = Host.addrOf (k + 255) → Kp nlCl st.data st'.data → Free T 10 0 T.length →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  rcases hs with ⟨h0, hcx, hpc⟩ | ⟨h16, e, he, he', hax, hcx, hpc⟩ | ⟨h16, hax, hcx, hpc⟩
  · refine byte_loop hp s192 (A := .r13) (I := .rcx) (N := .r15) (x := 10) (f := 260) (g := 255) (by decide +kernel)
      (by decide) (a := 0) ⟨Nat.le_refl T.length, by omega⟩ 0 st hT (h13.trans (BitVec.add_zero _).symm) hcx
      (by rw [h15, Nat.sub_zero]) (by omega) Free.nil hpc (fun st2 m p1 p2 p3 p4 p5 p6 ↦ ?_) fun st2 p1 p2 p3 ↦
        none st2 p1 (p2.widen (by decide +kernel)) p3
    rw [Nat.zero_add] at p3 p5 p6
    exact found st2 m p1 (p2.widen (by decide +kernel)) p3 p4 p5 p6
  · refine byte_loop hp s211 (A := .r13) (I := .rcx) (N := .rax) (x := 10) (f := 260) (g := 217) (by decide +kernel)
      (by decide) (a := 0) (e := e) (by omega) 0 st hT (h13.trans (BitVec.add_zero _).symm) hcx
      (by rw [hax, Nat.sub_zero]) (by omega) Free.nil hpc (fun st2 m p1 p2 p3 p4 p5 p6 ↦ ?_) fun st2 p1 p2 p3 ↦ ?_
    · rw [Nat.zero_add] at p3 p5 p6
      exact found st2 m p1 (p2.widen (by decide +kernel)) (by omega) p4 p5 p6
    have hk2 : Kp nlCl st.data st2.data := p2.widen (by decide +kernel)
    have a2 : reg st2.data .rax = BitVec.ofNat 64 e := (p2.regs .rax rfl).trans hax
    have b2 : reg st2.data .r15 = BitVec.ofNat 64 T.length := (p2.regs .r15 rfl).trans h15
    have e2 : ∀ env : Env, env.regs = st2.data.regs.get64 →
        (Sym.bin .add .W64 (.reg .r15) (.lit 18446744073709551600)).eval env = BitVec.ofNat 64 (T.length - 16) :=
      fun env henv ↦ by
        rw [add64]
        show env.regs .r15 + BitVec.ofNat 64 18446744073709551600 = _
        rw [henv]
        exact (congrArg (· + _) b2).trans (num16 h16)
    refine PerfCores.ro_walk hp s217 (by decide +kernel) nlCl (by decide +kernel) p1 [] trivial rfl trivial trivial
      trivial trivial ⟨fun st3 hr hc hs hk ↦ ?_, fun st3 hr hc hs hk ↦ ?_, trivial⟩
    · exact nl242 hp (hT.of_mem (hk.mem.trans p2.mem)) hlt ((hr .r13 _ rfl).trans ((p2.regs .r13 rfl).trans h13))
        ((hr .r15 _ rfl).trans b2) (by omega) ((hr .rax _ rfl).trans a2) p3 hs
        (fun st4 m q1 q2 ↦ found st4 m q1 ((hk2.trans hk).trans q2)) fun st4 q1 q2 ↦ none st4 q1 ((hk2.trans hk).trans
            q2)
    · have h1 := le_of_above hc.1 a2 (e2 _ rfl) (by omega) (by omega)
      exact nl227 hp (hT.of_mem (hk.mem.trans p2.mem)) hlt (by rw [hk.mem, p2.mem]; exact hK)
        ((hr .r13 _ rfl).trans ((p2.regs .r13 rfl).trans h13)) ((hr .r15 _ rfl).trans b2) (by omega)
        ((hr .rax _ rfl).trans a2) ((hr .rcx _ rfl).trans (e2 _ rfl)) p3 hs
        (fun st4 m q1 q2 ↦ found st4 m q1 ((hk2.trans hk).trans q2)) fun st4 q1 q2 ↦ none st4 q1 ((hk2.trans hk).trans
            q2)
  · exact nl227 hp hT hlt hK h13 h15 (e := 0) (by omega) hax hcx Free.nil hpc found none

/-! ## The search for the first space -/

/-- The registers of the search for a space. -/
@[expose] def spCl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r14]

/-- A space is found: the next search starts behind it. The code compares the byte again. -/
theorem sp415 (hp : NativeRustcX64.Placed code k) (hT : TextAt st.data.dmem b T) (hlt : T.length < 2 ^ 64)
    (_ : reg st.data .r11 = b) (h12 : reg st.data .r12 = BitVec.ofNat 64 T.length) (hax : reg st.data .rax = 0#64)
    (hcx : reg st.data .rcx = b) {m : Nat} (hm : m < T.length) (hdi : reg st.data .rdi = BitVec.ofNat 64 m)
    (hg : T[m]? = some 32) (hf : Free T 32 0 m) (hpc : st.pc = Host.addrOf (k + 415))
    (found : ∀ st' m, st'.pc = Host.addrOf (k + 428) → Kp spCl st.data st'.data → m < T.length →
      reg st'.data .r14 = BitVec.ofNat 64 (m + 1) → T[m]? = some 32 → Free T 32 0 m →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨rg, hrg⟩ : ∃ rg, rg = [(b + BitVec.ofNat 64 m, 1)] := ⟨_, rfl⟩
  have e1 : (Sym.bin .add .W64 (.reg .rdi) (.reg .rax)).eval (roE st.data rg) = BitVec.ofNat 64 m := by
    rw [add64]
    show reg st.data .rdi + reg st.data .rax = _
    rw [hdi, hax, BitVec.add_zero]
  have e2 : (Sym.bin .add .W64 (.bin .add .W64 (.reg .rax) (.reg .rdi)) (.lit 1)).eval (roE st.data rg) =
      BitVec.ofNat 64 (m + 1) := by
    rw [add64, add64]
    show reg st.data .rax + reg st.data .rdi + BitVec.ofNat 64 1 = _
    rw [hdi, hax, BitVec.zero_add, ofNat_add']
  have d1 : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rdi) (.reg .rax)) (.reg .r12))).eval (roE st.data rg) ≠
      true := fun h ↦ by
    have h1 := of_decide_eq_false (ult64.symm.trans (of_not_t h))
    rw [e1, show (Sym.reg .r12).eval (roE st.data rg) = _ from h12, nlit (by omega), nlit hlt] at h1
    exact h1 hm
  have d2 : (SBool.not (.cmp .eq .W8 (.load 0 0 1) (.lit 32))).eval (roE st.data rg) ≠ true := fun h ↦ by
    refine byteC_f (x := 32) (of_not_t h) (by decide) ?_
    rw [hrg]
    show st.data.dmem.get? (b + BitVec.ofNat 64 m + BitVec.ofNat 64 0) = _
    rw [BitVec.add_zero, hT.get hm, hg]
    rfl
  refine PerfCores.ro_walk hp s415 (by decide +kernel) spCl (by decide +kernel) hpc rg
      (by rw [hrg]; exact ⟨rfl, trivial⟩)
    (by rw [hrg]; rfl) (by rw [hrg]; exact ⟨hT.piece (by omega) Nat.one_pos, trivial⟩) trivial trivial
    ⟨alias0 (add64.trans ?_), trivial⟩
    ⟨fun _ _ hc _ _ ↦ absurd hc.2.1 d1, fun _ _ hc _ _ ↦ absurd hc.2.1 d1, fun _ _ hc _ _ ↦ absurd hc.2.1 d2,
      fun _ _ hc _ _ ↦ absurd hc.2.1 d2, fun st' hr _ hs hk ↦ ?_, trivial⟩
  · show reg st.data .rcx + reg st.data .rdi = _
    rw [hcx, hdi, hrg]
    rfl
  · exact found st' m hs hk hm ((hr .r14 _ rfl).trans e2) hg hf

/-- The rest, byte by byte. -/
theorem sp397 (hp : NativeRustcX64.Placed code k) (hT : TextAt st.data.dmem b T) (hlt : T.length < 2 ^ 64)
    (h11 : reg st.data .r11 = b) (h12 : reg st.data .r12 = BitVec.ofNat 64 T.length) (hax : reg st.data .rax = 0#64)
    (hcx : reg st.data .rcx = b) (hdx : reg st.data .rdx = BitVec.ofNat 64 T.length) {e : Nat} (he : e ≤ T.length)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 e) (hf : Free T 32 0 e) (hpc : st.pc = Host.addrOf (k + 397))
    (found : ∀ st' m, st'.pc = Host.addrOf (k + 428) → Kp spCl st.data st'.data → m < T.length →
      reg st'.data .r14 = BitVec.ofNat 64 (m + 1) → T[m]? = some 32 → Free T 32 0 m →
      Eventually (step1 Host.exe) Q st')
    (none : ∀ st', st'.pc = Host.addrOf (k + 727) → Kp spCl st.data st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine PerfCores.ro_walk hp s397 (by decide +kernel) spCl (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun st' hr hc hs hk ↦ none st' hs hk, fun st' hr hc hs hk ↦ ?_, trivial⟩
  have h1 : reg st.data .rdx ≠ reg st.data .rsi := of_ne hc.1
  rw [hdx, hsi] at h1
  have h2 : T.length ≠ e := fun h ↦ h1 (by rw [h])
  have hdx' : reg st'.data .rdx = b + BitVec.ofNat 64 e := by
    refine (hr .rdx _ rfl).trans (add64.trans ?_)
    show reg st.data .rcx + reg st.data .rsi = _
    rw [hcx, hsi]
  have h8 : reg st'.data .r8 = BitVec.ofNat 64 (T.length - e) := by
    refine (hr .r8 _ rfl).trans (sub64.trans ?_)
    rw [sub64]
    show reg st.data .r12 - reg st.data .rsi - reg st.data .rax = _
    rw [h12, hsi, hax, ofNat_sub' he, BitVec.sub_zero]
  refine byte_loop hp s406 (A := .rdx) (I := .rdi) (N := .r8) (x := 32) (f := 413) (g := 727) (by decide +kernel)
    (by decide) (a := e) ⟨Nat.le_refl T.length, by omega⟩ 0 st' (hT.of_mem hk.mem) hdx' (hr .rdi _ rfl) h8 (by omega)
        Free.nil
    hs (fun st2 m p1 p2 p3 p4 p5 p6 ↦ ?_) fun st2 p1 p2 _ ↦ none st2 p1 (hk.trans (p2.widen (by decide +kernel)))
  have hk2 : Kp spCl st.data st2.data := hk.trans (p2.widen (by decide +kernel))
  have g : ∀ r, [Reg64.rdi].contains r = false → ∀ v, s397.S1.reg r = some (.reg r) → reg st.data r = v →
      reg st2.data r = v := fun r h1 v h2 h3 ↦ (p2.regs r h1).trans ((hr r _ h2).trans h3)
  refine PerfCores.ro_walk hp s413 (by decide +kernel) spCl (by decide +kernel) p1 [] trivial rfl trivial trivial
    trivial trivial ⟨fun st3 hr3 _ hs3 hk3 ↦ ?_, trivial⟩
  refine sp415 hp (hT.of_mem (hk3.mem.trans (p2.mem.trans hk.mem))) hlt
    ((hr3 .r11 _ rfl).trans (g .r11 rfl _ rfl h11)) ((hr3 .r12 _ rfl).trans (g .r12 rfl _ rfl h12))
    ((hr3 .rax _ rfl).trans (g .rax rfl _ rfl hax)) ((hr3 .rcx _ rfl).trans (g .rcx rfl _ rfl hcx)) p3 ?_ p5
    (hf.append p6) hs3 fun st4 m q1 q2 ↦ found st4 m q1 ((hk2.trans hk3).trans q2)
  refine (hr3 .rdi _ rfl).trans (add64.trans ?_)
  show reg st2.data .rsi + reg st2.data .rdi = _
  rw [p4, g .rsi rfl _ rfl hsi, ofNat_add']

/-- The 16-byte loop, and the rest. -/
theorem sp382 (hp : NativeRustcX64.Placed code k) (hT : TextAt st.data.dmem b T) (hlt : T.length < 2 ^ 64)
    (hK : VecKs st.data.dmem ".LCPI1115_3" ".LCPI1115_4" ".LCPI1115_2" 32)
    (h11 : reg st.data .r11 = b) (h12 : reg st.data .r12 = BitVec.ofNat 64 T.length) (hax : reg st.data .rax = 0#64)
    (hcx : reg st.data .rcx = b) (hdx : reg st.data .rdx = BitVec.ofNat 64 T.length) {e : Nat} (he : e + 16 ≤ T.length)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 e) (hdi : reg st.data .rdi = BitVec.ofNat 64 (T.length - 16))
    (hf : Free T 32 0 e) (hpc : st.pc = Host.addrOf (k + 382))
    (found : ∀ st' m, st'.pc = Host.addrOf (k + 428) → Kp spCl st.data st'.data → m < T.length →
      reg st'.data .r14 = BitVec.ofNat 64 (m + 1) → T[m]? = some 32 → Free T 32 0 m →
      Eventually (step1 Host.exe) Q st')
    (none : ∀ st', st'.pc = Host.addrOf (k + 727) → Kp spCl st.data st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine vec_loop hp s382 (cl := [.rsi, .r8, .r9, .r10]) (A := .rcx) (I := .rsi) (L := .rdi) (x := 32) (g := 397)
    (by decide +kernel) (by decide) (a := 0) ⟨Nat.le_refl T.length, by omega⟩ (by omega) e st hT hK
    (hcx.trans (BitVec.add_zero _).symm) hsi (by rw [hdi, Nat.sub_zero]) (by omega) (by rwa [Nat.zero_add]) hpc
    fun st' m p1 p2 p3 p4 p5 ↦ ?_
  have hk : Kp spCl st.data st'.data := p2.widen (by decide +kernel)
  rw [Nat.zero_add] at p3 p5
  exact sp397 hp (hT.of_mem p2.mem) hlt ((p2.regs .r11 rfl).trans h11) ((p2.regs .r12 rfl).trans h12)
    ((p2.regs .rax rfl).trans hax) ((p2.regs .rcx rfl).trans hcx) ((p2.regs .rdx rfl).trans hdx) p3 p4 p5 p1
    (fun st2 m q1 q2 ↦ found st2 m q1 (hk.trans q2)) fun st2 q1 q2 ↦ none st2 q1 (hk.trans q2)

/-- **The search for the first space** of the text `T` at R11: to `428`, R14 behind it, or to `727`. -/
theorem sp_scan (hp : NativeRustcX64.Placed code k) (hT : TextAt st.data.dmem b T) (hlt : T.length < 2 ^ 64)
    (hK : VecKs st.data.dmem ".LCPI1115_3" ".LCPI1115_4" ".LCPI1115_2" 32)
    (h11 : reg st.data .r11 = b) (h12 : reg st.data .r12 = BitVec.ofNat 64 T.length) (hax : reg st.data .rax = 0#64)
    (hpc : st.pc = Host.addrOf (k + 343))
    (found : ∀ st' m, st'.pc = Host.addrOf (k + 428) → Kp spCl st.data st'.data → m < T.length →
      reg st'.data .r14 = BitVec.ofNat 64 (m + 1) → T[m]? = some 32 → Free T 32 0 m →
      Eventually (step1 Host.exe) Q st')
    (none : ∀ st', st'.pc = Host.addrOf (k + 727) → Kp spCl st.data st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have v1 : ∀ rg, (Sym.bin .add .W64 (.reg .r11) (.reg .rax)).eval (roE st.data rg) = b := fun rg ↦ by
    rw [add64]
    show reg st.data .r11 + reg st.data .rax = _
    rw [h11, hax, BitVec.add_zero]
  have v2 : ∀ rg, (Sym.bin .sub .W64 (.reg .r12) (.reg .rax)).eval (roE st.data rg) = BitVec.ofNat 64 T.length :=
    fun rg ↦ by
      rw [sub64]
      show reg st.data .r12 - reg st.data .rax = _
      rw [h12, hax, BitVec.sub_zero]
  have c16 : ∀ rg, (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r12) (.reg .rax)) (.lit 15)))
      (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.reg .rax)) (.lit 15)))).eval (roE st.data rg) =
        decide (15 < T.length) := fun rg ↦ by
    rw [above64, v2, nlit hlt]
    rfl
  refine PerfCores.ro_walk hp s343 (by decide +kernel) spCl (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ none st' hs hk,
      fun st' hr hc hs hk ↦ ?_, trivial⟩
  all_goals
    have hT' := hT.of_mem hk.mem
    have a11 := (hr .r11 _ rfl).trans h11
    have a12 := (hr .r12 _ rfl).trans h12
    have aax := (hr .rax _ rfl).trans hax
    have acx := (hr .rcx _ rfl).trans (v1 _)
    have adx := (hr .rdx _ rfl).trans (v2 _)
  · -- Up to a multiple of `8`.
    have h16 := of_decide_eq_true ((c16 _).symm.trans hc.2.1)
    have hwr := hT.2
    unfold NoWrap at hwr
    obtain ⟨e, he⟩ : ∃ e, e = (reg st'.data .rsi).toNat := ⟨_, rfl⟩
    have esi : reg st'.data .rsi = BitVec.ofNat 64 e := by rw [he, ofNat_self]
    have ev : reg st'.data .rsi = ((b + BitVec.ofNat 64 7) &&& BitVec.ofNat 64 18446744073709551608) - b := by
      refine (hr .rsi _ rfl).trans (sub64.trans ?_)
      rw [ev_and, add64, v1]
      rfl
    have he7 : e ≤ 7 := by rw [he, ev]; exact up8 (by omega) (by decide)
    have he0 : 0 < e := by
      refine Nat.pos_of_ne_zero fun h0 ↦ of_ne (of_not_t hc.1) ?_
      rw [ev_and, add64, v1]
      have h1 : reg st'.data .rsi = 0#64 := by rw [esi, h0]
      rw [ev] at h1
      have h2 := congrArg (· + b) h1
      simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h2
      exact h2
    refine byte_loop hp s371 (A := .rcx) (I := .rdi) (N := .rsi) (x := 32) (f := 415) (g := 377) (by decide +kernel)
      (by decide) (a := 0) (e := e) (by omega) 0 st' hT' (acx.trans (BitVec.add_zero _).symm) (hr .rdi _ rfl)
      (by rw [esi, Nat.sub_zero]) (by omega) Free.nil hs (fun st2 m p1 p2 p3 p4 p5 p6 ↦ ?_) fun st2 p1 p2 p3 ↦ ?_
    · rw [Nat.zero_add] at p3 p5 p6
      have hk2 : Kp spCl st.data st2.data := hk.trans (p2.widen (by decide +kernel))
      exact sp415 hp (hT'.of_mem p2.mem) hlt ((p2.regs .r11 rfl).trans a11) ((p2.regs .r12 rfl).trans a12)
        ((p2.regs .rax rfl).trans aax) ((p2.regs .rcx rfl).trans acx) (by omega) p4 p5 p6 p1
        fun st4 m q1 q2 ↦ found st4 m q1 (hk2.trans q2)
    have hk2 : Kp spCl st.data st2.data := hk.trans (p2.widen (by decide +kernel))
    have bdx := (p2.regs .rdx rfl).trans adx
    have bsi := (p2.regs .rsi rfl).trans esi
    have e2 : ∀ rg, (Sym.bin .add .W64 (.reg .rdx) (.lit 18446744073709551600)).eval (roE st2.data rg) =
        BitVec.ofNat 64 (T.length - 16) := fun rg ↦ by
      rw [add64]
      show reg st2.data .rdx + BitVec.ofNat 64 18446744073709551600 = _
      rw [bdx, num16 (by omega)]
    refine PerfCores.ro_walk hp s377 (by decide +kernel) spCl (by decide +kernel) p1 [] trivial rfl trivial trivial
      trivial trivial ⟨fun st3 hr3 hc3 hs3 hk3 ↦ ?_, fun st3 hr3 hc3 hs3 hk3 ↦ ?_, trivial⟩
    · exact sp397 hp (hT'.of_mem (hk3.mem.trans p2.mem)) hlt ((hr3 .r11 _ rfl).trans ((p2.regs .r11 rfl).trans a11))
        ((hr3 .r12 _ rfl).trans ((p2.regs .r12 rfl).trans a12)) ((hr3 .rax _ rfl).trans ((p2.regs .rax rfl).trans aax))
        ((hr3 .rcx _ rfl).trans ((p2.regs .rcx rfl).trans acx)) ((hr3 .rdx _ rfl).trans bdx) (by omega)
        ((hr3 .rsi _ rfl).trans bsi) p3 hs3 (fun st4 m q1 q2 ↦ found st4 m q1 ((hk2.trans hk3).trans q2))
        fun st4 q1 q2 ↦ none st4 q1 ((hk2.trans hk3).trans q2)
    · have h1 := le_of_above hc3.1 bsi (e2 _) (by omega) (by omega)
      exact sp382 hp (hT'.of_mem (hk3.mem.trans p2.mem)) hlt (by rw [hk3.mem, p2.mem, hk.mem]; exact hK)
        ((hr3 .r11 _ rfl).trans ((p2.regs .r11 rfl).trans a11))
        ((hr3 .r12 _ rfl).trans ((p2.regs .r12 rfl).trans a12)) ((hr3 .rax _ rfl).trans ((p2.regs .rax rfl).trans aax))
        ((hr3 .rcx _ rfl).trans ((p2.regs .rcx rfl).trans acx)) ((hr3 .rdx _ rfl).trans bdx) (by omega)
        ((hr3 .rsi _ rfl).trans bsi) ((hr3 .rdi _ rfl).trans (e2 _)) p3 hs3
        (fun st4 m q1 q2 ↦ found st4 m q1 ((hk2.trans hk3).trans q2)) fun st4 q1 q2 ↦ none st4 q1 ((hk2.trans
            hk3).trans q2)
  · have h16 := of_decide_eq_true ((c16 _).symm.trans hc.2.1)
    refine sp382 hp hT' hlt (by rw [hk.mem]; exact hK) a11 a12 aax acx adx (e := 0) (by omega) (hr .rsi _ rfl) ?_
      Free.nil hs (fun st4 m q1 q2 ↦ found st4 m q1 (hk.trans q2)) fun st4 q1 q2 ↦ none st4 q1 (hk.trans q2)
    refine (hr .rdi _ rfl).trans (add64.trans ?_)
    rw [v2]
    exact num16 (by omega)
  · have h1 : (Sym.reg .r12).eval _ ≠ (Sym.reg .rax).eval _ := of_ne hc.1
    have h0 : 0 < T.length := Nat.pos_of_ne_zero fun h ↦ h1 (h12.trans (by rw [h]; exact hax.symm))
    refine byte_loop hp s353 (A := .rcx) (I := .rdi) (N := .rdx) (x := 32) (f := 415) (g := 727) (by decide +kernel)
      (by decide) (a := 0) ⟨Nat.le_refl T.length, by omega⟩ 0 st' hT' (acx.trans (BitVec.add_zero _).symm) (hr .rdi _
          rfl)
      (by rw [adx, Nat.sub_zero]) (by omega) Free.nil hs (fun st2 m p1 p2 p3 p4 p5 p6 ↦ ?_) fun st2 p1 p2 _ ↦
        none st2 p1 (hk.trans (p2.widen (by decide +kernel)))
    rw [Nat.zero_add] at p3 p5 p6
    have hk2 : Kp spCl st.data st2.data := hk.trans (p2.widen (by decide +kernel))
    exact sp415 hp (hT'.of_mem p2.mem) hlt ((p2.regs .r11 rfl).trans a11) ((p2.regs .r12 rfl).trans a12)
      ((p2.regs .rax rfl).trans aax) ((p2.regs .rcx rfl).trans acx) p3 p4 p5 p6 p1
      fun st4 m q1 q2 ↦ found st4 m q1 (hk2.trans q2)

end

end

end ProverAsm.Runtime.Topo.Mount
