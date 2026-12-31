module

public import ProverAsm.Runtime.X64.Decoder.Reader
public import ProverAsm.Runtime.X64.Decoder.Leaf
public import ProverAsm.Runtime.X64.Decoder.Disp
public import ProverAsm.Runtime.X64.Decoder.Match
import ProverAsm.Heavy

/-!
# A fast test of a function's code in a file

The bridge's `matchX64Program` decodes each instruction and compares it. Here the kernel makes the directives again from the bytes (`buildM`): it decodes each
instruction by the leaf of its first bytes (`Leaf`), from a number that holds its bytes (`rdW`). The test is `buildM … ds … = ds`, so the kernel compares terms
and evaluates no `==` of two instructions. A witness `Tag` for each instruction says how, and names the leaf.

- **`buildM_ok`**: a piece (`Match`) from the test; `Match.append` joins two pieces;
- **`slice_of_match`**: with the file's tree (`FileTab`), the whole function: its range is in the file, and `matchX64Program` accepts the bytes there.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64
open ParseFast (Rd)

@[expose] public section

variable {t : NatTree} {a z : Nat}

/-! ## One instruction -/

/-- The instruction of `n` bytes at `off`, whose bytes are `x`, by the leaf `f`. -/
noncomputable def decN (f : Leaf) (r : Rd) (va off n x : Nat) : Option Instr :=
  bif Nat.ble f.m n && Nat.beq (x % 256 ^ f.m) f.key then
    match f.F (rdW x off n r) off (va + off) with
    | .ok (d, len) => bif Nat.beq len n then some d else none
    | .error _ => none
  else none

theorem keyed {off n m key x : Nat} (hx : x = numN t (a + off) n) (hn : n ≤ 1024) (hz : off + n ≤ z)
    (h : (Nat.ble m n && Nat.beq (x % 256 ^ m) key) = true) : Keyed (winAt t a z) off m key := by
  intro i hi
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at h hi
  have h1 := num_field t (a + off) (a := 0) (b := m) (c := n) (by omega) hn
  rw [Nat.pow_zero, Nat.div_one, ← hx, h.2, Nat.add_zero] at h1
  rw [winAt_u8 (by omega), ← h1, show 256 = 256 ^ 1 from rfl, ← Nat.pow_mul, Nat.one_mul, ← num_field t _ (by omega) (by omega), ← byte_num,
    UInt8.ofNat_toNat, Nat.add_assoc]

theorem decN_ok {f : Leaf} {bs : ByteArray} (hr : Rd.of bs = winAt t a z) {va off n x : Nat} (hx : x = numN t (a + off) n)
    (hn : n ≤ 1024) (hz : off + n ≤ z) {d : Instr} (h : decN f (winAt t a z) va off n x = some d) :
    decodeX64Instr bs off (va + off) = .ok (d, n) := by
  unfold decN at h
  cases h0 : Nat.ble f.m n && Nat.beq (x % 256 ^ f.m) f.key with
  | false => rw [h0] at h; cases h
  | true =>
    rw [h0, Bool.cond_true, rdW_eq hx hn hz, ← f.ok _ _ _ (keyed hx hn hz h0), ← hr, ← RdDec.decodeX64Instr_eq] at h
    split at h
    · next d' len e =>
      cases h1 : Nat.beq len n with
      | true =>
        rw [h1] at h
        rw [e, Nat.eq_of_beq_eq_true h1, Option.some.inj h]
      | false => rw [h1] at h; cases h
    · cases h

/-- The conditional jump of `n` bytes at `off`, to the label `l` at `c`. -/
noncomputable def jccN (f : JLeaf) (l : Label) (c : Nat) (r : Rd) (va off n x : Nat) : Option Instr :=
  bif Nat.ble f.m n && Nat.beq (x % 256 ^ f.m) f.key then
    match relOf f.wide (rdW x off n r) (off + f.m) with
    | .ok (v, p) => bif Nat.beq (p - off) n && Nat.beq (Int64.ofNat (va + off + (p - off)) + v).toBitVec.toNat c then
        some (.regular .W64 .W64 (.jcc f.cc l)) else none
    | .error _ => none
  else none

theorem jccN_ok {f : JLeaf} {bs : ByteArray} (hr : Rd.of bs = winAt t a z) {va off n x : Nat} (hx : x = numN t (a + off) n)
    (hn : n ≤ 1024) (hz : off + n ≤ z) {l : Label} {c : Nat} {i : Instr} (h : jccN f l c (winAt t a z) va off n x = some i) :
    i = .regular .W64 .W64 (.jcc f.cc l) ∧
      decodeX64Instr bs off (va + off) = .ok (.regular .W64 .W64 (.jcc f.cc (hexNat c)), n) := by
  unfold jccN at h
  cases h0 : Nat.ble f.m n && Nat.beq (x % 256 ^ f.m) f.key with
  | false => rw [h0] at h; cases h
  | true =>
    rw [h0, Bool.cond_true, rdW_eq hx hn hz] at h
    split at h
    · next v p e =>
      cases h1 : Nat.beq (p - off) n && Nat.beq (Int64.ofNat (va + off + (p - off)) + v).toBitVec.toNat c with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h1
        refine ⟨(Option.some.inj h).symm, ?_⟩
        rw [RdDec.decodeX64Instr_eq, hr, f.ok _ _ _ v p (keyed hx hn hz h0) e, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h2]
    · cases h

/-- The labels that branches go to, with their addresses. -/
inductive LTab
  | nil
  | node (j : Nat) (l : Label) (a : Nat) (x y : LTab)

def LTab.get : LTab → Nat → Option (Label × Nat)
  | .nil, _ => none
  | .node j l a x y, i => bif Nat.beq i j then some (l, a) else bif Nat.blt i j then x.get i else y.get i

/-- Each label of the table has its address. -/
def LTab.At (adr : Label → Option Nat) : LTab → Prop
  | .nil => True
  | .node _ l a x y => adr l = some a ∧ x.At adr ∧ y.At adr

theorem LTab.get_at {adr : Label → Option Nat} {l : Label} {a : Nat} : ∀ {L : LTab} {i : Nat}, L.At adr → L.get i = some (l, a) → adr l = some a
  | .nil, _, _, h => by cases h
  | .node j _ _ x y, i, ok, h => by
    unfold LTab.get at h
    cases e1 : Nat.beq i j with
    | true => rw [e1] at h; cases h; exact ok.1
    | false =>
      rw [e1, Bool.cond_false] at h
      cases e2 : Nat.blt i j with
      | true => rw [e2] at h; exact get_at ok.2.1 h
      | false => rw [e2] at h; exact get_at ok.2.2 h

/-- The table with the number of each label (`labelKey`) for the label. -/
inductive KTab
  | nil
  | node (j k a : Nat) (x y : KTab)

def KTab.labels : KTab → LTab
  | .nil => .nil
  | .node j k a x y => .node j (strK k) a x.labels y.labels

/-- The labels of the table have their addresses in `lk`, by their numbers. -/
def KTab.atK (lk : Nat → Option Nat) : KTab → Bool
  | .nil => true
  | .node _ k a x y => (okS k && match lk k with
      | some b => Nat.beq b a
      | none => false) && x.atK lk && y.atK lk

/-- **The addresses of the table's labels**, from their numbers. For literals `L = K.labels` is `rfl`. -/
theorem KTab.atK_ok {adr : Label → Option Nat} {lk : Nat → Option Nat} (hk : ∀ l, adr l = lk (labelKey l)) :
    ∀ {K : KTab}, K.atK lk = true → K.labels.At adr
  | .nil, _ => trivial
  | .node _ k _ _ _, h => by
    unfold KTab.atK at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h0, h2⟩, h3⟩, h4⟩ := h
    refine ⟨?_, atK_ok hk h3, atK_ok hk h4⟩
    rw [hk, key_strK h0]
    split at h2
    · next b e => rw [e, Nat.eq_of_beq_eq_true h2]
    · cases h2

/-! ## Pieces -/

variable {bs : ByteArray} {va : Nat} {adr : Label → Option Nat} {ext : Label → Bool}

/-- How to test an instruction, with the leaf of its first bytes: `p`: the decoded instruction is the program's; `b`: a jump or call to the label with the
index `j`; `c`: a conditional jump to it; `m`: a memory operand with the displacement `dispE g k l`, for that label; `s`: `x64InstrMatches` itself. -/
inductive Tag
  | p (f : Leaf)
  | b (f : Leaf) (j : Nat)
  | c (f : JLeaf) (j : Nat)
  | m (f : Leaf) (j g : Nat) (k : Int64)
  | s (f : Leaf)

def bad : Directive := .label ""

/-- The instruction made again from its bytes `x`. -/
noncomputable def oneM (L : LTab) (lk : Nat → Option Nat) (ext : Label → Bool) (r : Rd) (va off n x : Nat) (i : Instr) : Tag → Option Instr
  | .p f => decN f r va off n x
  | .m f j g k => (L.get j).bind fun p ↦ (decN f r va off n x).bind fun d ↦ (dispOf d).bind fun v ↦
    bif valueK (va + off + n) p.2 (dispE g k p.1) v then some (setDisp (dispE g k p.1) d) else none
  | .c f j => (L.get j).bind fun p ↦ jccN f p.1 p.2 r va off n x
  | .b f j => (L.get j).bind fun p ↦ (decN f r va off n x).bind (branch p.1 p.2)
  | .s f => (decN f r va off n x).bind fun d ↦ bif x64InstrMatches i d (va + off) (va + off + n) (fun l ↦ lk (labelKey l)) ext then some i else none

def padK (r : Rd) (va c off n : Nat) : Bool := !Nat.beq c 0 && Nat.beq ((c - (va + off) % c) % c) n && RdDec.checkNopPadding r off n

def dirO : Option Instr → Directive
  | some i => .instr i
  | none => bad

/-- **The directives `ds` made again from the bytes**; `X` is the number of the bytes from `s`. -/
noncomputable def buildM (L : LTab) (lk : Nat → Option Nat) (ext : Label → Bool) (r : Rd) (va X s : Nat) : Program → List Nat → List Tag → Nat → Nat → Program
  | [], [], _, off, e => bif Nat.beq off e then [] else [bad]
  | .label l :: ds, ns, ts, off, e => .label l :: buildM L lk ext r va X s ds ns ts off e
  | .instr i :: ds, n :: ns, g :: ts, off, e =>
    bif Nat.ble 1 n then
      (force ((X >>> (8 * (off - s))) % 256 ^ n) fun x ↦ dirO (oneM L lk ext r va off n x i g)) ::
        force (off + n) fun o ↦ buildM L lk ext r va X s ds ns ts o e
    else []
  | .align c (some 0x90) :: ds, n :: ns, ts, off, e =>
    bif Nat.ble 1 n && padK r va c off n then .align c (some 0x90) :: force (off + n) fun o ↦ buildM L lk ext r va X s ds ns ts o e else []
  | [], _, _, _, _ => [bad]
  | _, _, _, _, _ => []

variable {L : LTab} {lk : Nat → Option Nat} {X s : Nat}

/-- **One instruction**: the bridge decodes `n` bytes, and the result matches. -/
theorem oneM_ok (hr : Rd.of bs = winAt t a z) (hk : ∀ l, adr l = lk (labelKey l)) (hL : L.At adr) {off n x : Nat} (hx : x = numN t (a + off) n)
    (hn : n ≤ 1024) (hz : off + n ≤ z) {i : Instr} {g : Tag} (h : oneM L lk ext (winAt t a z) va off n x i g = some i) :
    ∃ d, decodeX64Instr bs off (va + off) = .ok (d, n) ∧ x64InstrMatches i d (va + off) (va + off + n) adr ext = true := by
  cases g with
  | p f => exact ⟨i, decN_ok hr hx hn hz h, by unfold x64InstrMatches; rw [ite_eq_left (beq_self_eq_true _)]⟩
  | m f j g k =>
    obtain ⟨⟨l, c⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, e2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, e3, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    cases e4 : valueK (va + off + n) c (dispE g k l) v with
    | false => rw [e4] at h; cases h
    | true =>
      rw [e4] at h
      cases h
      obtain ⟨e5, e6⟩ := dispOf_ok e3
      refine ⟨d, decN_ok hr hx hn hz e2, ?_⟩
      have := match_disp (pc := va + off) (ext := ext) e5 (LTab.get_at hL e1) e4
      rwa [e6] at this
  | c f j =>
    obtain ⟨⟨l, c⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, e2⟩ := jccN_ok hr hx hn hz h
    exact ⟨_, e2, jcc_ok (LTab.get_at hL e1) _ _ _ _⟩
  | b f j =>
    obtain ⟨⟨l, c⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, e2, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨d, decN_ok hr hx hn hz e2, branch_match (LTab.get_at hL e1) h _ _ _⟩
  | s f =>
    obtain ⟨d, e1, h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨d, decN_ok hr hx hn hz e1, ?_⟩
    rw [funext hk]
    cases e : x64InstrMatches i d (va + off) (va + off + n) (fun l ↦ lk (labelKey l)) ext with
    | true => rfl
    | false => rw [e] at h; cases h

/-- **A piece from the fast test.** For literals `h` is an equation that only the kernel checks. -/
theorem buildM_ok (hr : Rd.of bs = winAt t a z) (hk : ∀ l, adr l = lk (labelKey l)) (hL : L.At adr) {K : Nat} (hK : K ≤ 1024)
    (hX : X = numN t (a + s) K) : ∀ {ds : Program} {ns : List Nat} {ts : List Tag} {off e : Nat}, s ≤ off → e ≤ s + K → e ≤ z →
      buildM L lk ext (winAt t a z) va X s ds ns ts off e = ds → off ≤ e ∧ Match bs va adr ext ds ns off e := by
  intro ds
  induction ds with
  | nil =>
    intro ns ts off e _ _ _ h
    cases ns with
    | nil =>
      unfold buildM at h
      cases e1 : Nat.beq off e with
      | true => obtain rfl := Nat.eq_of_beq_eq_true e1; exact ⟨Nat.le_refl _, .nil _⟩
      | false => rw [e1] at h; cases h
    | cons n ns => cases h
  | cons d ds ih =>
    intro ns ts off e h1 h2 h3 h
    unfold buildM at h
    split at h
    · next hd => cases hd
    · next hd =>
      cases hd
      obtain ⟨h5, h6⟩ := ih h1 h2 h3 (List.cons.inj h).2
      exact ⟨h5, .label _ h6⟩
    · next i _ n ns g ts hd =>
      cases hd
      rename_i off e _ _ _ _ _
      cases e1 : Nat.ble 1 n with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1, Bool.cond_true, force_eq, force_eq] at h
        obtain ⟨h5, h6⟩ := List.cons.inj h
        obtain ⟨h7, h8⟩ := ih (by omega) h2 h3 h6
        have hx : (X >>> (8 * (off - s))) % 256 ^ n = numN t (a + off) n := by
          rw [hX, num_shift t _ (by omega) hK, show a + s + (off - s) = a + off by omega]
        have h5 : oneM L lk ext (winAt t a z) va off n ((X >>> (8 * (off - s))) % 256 ^ n) i g = some i := by
          generalize oneM L lk ext (winAt t a z) va off n ((X >>> (8 * (off - s))) % 256 ^ n) i g = o at h5 ⊢
          cases o with
          | none => cases h5
          | some j => cases h5; rfl
        obtain ⟨d, h9, h10⟩ := oneM_ok hr hk hL hx (by omega) (by omega) h5
        exact ⟨by omega, .instr h9 (Nat.le_of_ble_eq_true e1) h10 h8⟩
    · next c _ n ns hd =>
      cases hd
      rename_i off e _ _ _ _ _
      cases e1 : Nat.ble 1 n && padK (winAt t a z) va c off n with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1, Bool.cond_true, force_eq] at h
        obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp e1
        have h4 := Nat.le_of_ble_eq_true h4
        obtain ⟨h7, h8⟩ := ih (by omega) h2 h3 (List.cons.inj h).2
        unfold padK at h5
        rw [← hr, ← RdDec.checkNopPadding_eq] at h5
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h5
        exact ⟨by omega, .align h5.1.1 h4 h5.1.2 h5.2 h8⟩
    · next hd _ => cases hd
    · cases h

/-! ## A function in the file -/

variable {f : File} {C : Ctx}

/-- **The function's code is in the file**: its range is in one segment, executable and not writable, and `matchX64Program` accepts the bytes there. -/
theorem slice_of_match (h : FileTab f C) {k o : Nat} (hc : codeAt C va k = some o) {ds : Program} {ns : List Nat}
    (hp : ∀ bs, Rd.of bs = winAt C.t o k → Match bs va adr ext ds ns 0 k) :
    ∃ bs, f.isExecNonWritable va k = true ∧ f.vaddrToSlice va k = some bs ∧ matchX64Program bs va ds adr ext = .ok ns := by
  obtain ⟨h1, h2, h3⟩ := codeAt_ok h hc
  refine ⟨_, h1, h2, Match.program ?_⟩
  have hz : (f.bytes.extract o (o + k)).size = k := by
    rw [ByteArray.size_extract, h.size_eq]
    omega
  rw [hz]
  exact hp _ (slice_rd h h3)

end

#guard_axioms buildM_ok
#guard_axioms slice_of_match
#guard_axioms KTab.atK_ok

end ProverAsm.Runtime.X64
