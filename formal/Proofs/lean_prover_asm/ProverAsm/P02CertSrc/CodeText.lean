module

public import ProverAsm.Runtime.X64.Decoder.Piece
public import ProverAsm.P02CertSrc.CodeMain
public import ProverAsm.Runtime.X64.KeyName
public import ProverAsm.P02CertSrc.Quiet
import ProverAsm.Heavy

/-!
# The code of a function from plain text

`groupM … = groupD …`: a group of pieces (at most 1,200 directives), each made again from the bytes by `buildM`. The directives are slices of the ingested code, so
the text has only numbers and tags. `From` joins the groups from the last one; `From.code` gives `CodeAt` of a stretch without a thread-local access;
`CodeAt.two` puts the linker's 12 bytes between two stretches; `SecCode.of_text` gives the clause.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ParseFast (Rd)

@[expose] public section

/-- A piece: its directives, its sizes, the byte where it ends, the tags. -/
abbrev PieceW := Nat × Nat × Nat × List Tag

/-- The pieces of a group, made again from the bytes; `ds` and `ns` start at the group. -/
noncomputable def groupM (t : NatTree) (o z : Nat) (L : LTab) (lk : Nat → Option Nat) (va : Nat) : List PieceW → Program → List Nat → Nat → List Program
  | [], _, _, _ => []
  | (k, m, w, ts) :: ps, ds, ns, u =>
    (force (numN t (o + u) (w - u)) fun X ↦ buildM L lk (fun _ ↦ false) (winAt t o z) va X u (ds.take k) (ns.take m) ts u w) ::
      groupM t o z L lk va ps (ds.drop k) (ns.drop m) w

/-- The directives of the group, piece by piece. -/
def groupD : List PieceW → Program → List Program
  | [], _ => []
  | (k, _, _, _) :: ps, ds => ds.take k :: groupD ps (ds.drop k)

/-- The pieces go from the directive `d`, the size `m` and the byte `u` to `d'`, `m'` and `w'`. -/
def groupFit (z d' m' w' : Nat) : List PieceW → Nat → Nat → Nat → Bool
  | [], d, m, u => Nat.beq d d' && Nat.beq m m' && Nat.beq u w'
  | (k, n, w, _) :: ps, d, m, u => Nat.ble u w && Nat.ble (w - u) 1024 && Nat.ble w z && groupFit z d' m' w' ps (d + k) (m + n) w

/-! No instruction names a `tls_index`: a test of each label's text is slow, so the text is compared with the table's, whose numbers have the test. -/

/-- The number of `@TLSLD`. -/
def idxNum : Nat := 77697028815305

/-- No label of the table ends in `@TLSLD`. -/
def KTab.clean : KTab → Bool
  | .nil => true
  | .node _ k _ x y => (okS k && noEnd idxNum k) && x.clean && y.clean

def notIdx (i : Instr) : Bool := !(instrLabels i).any (·.endsWith "@TLSLD")

/-- The labels of an instruction, from its tag. -/
def tagLab (L : LTab) (i : Instr) : Tag → List Label
  | .p _ => []
  | .b _ j | .c _ j | .m _ j _ _ => ((L.get j).map (·.1)).toList
  | .s _ => instrLabels i

/-- The labels of an instruction; none for the tag `p`, whose test is `quiet`. -/
def tagIn (i : Instr) : Tag → List Label
  | .p _ => []
  | _ => instrLabels i

def tagPlain (i : Instr) : Tag → Bool
  | .p _ => quiet i
  | .s _ => notIdx i
  | _ => true

def labsP : Program → List Tag → List (List Label)
  | .instr i :: ds, g :: ts => tagIn i g :: labsP ds ts
  | .instr _ :: _, [] => []
  | _ :: ds, ts => labsP ds ts
  | [], _ => []

def labsT (L : LTab) : Program → List Tag → List (List Label)
  | .instr i :: ds, g :: ts => tagLab L i g :: labsT L ds ts
  | .instr _ :: _, [] => []
  | _ :: ds, ts => labsT L ds ts
  | [], _ => []

/-- Each instruction has a tag; those without a label pass `quiet`, and those with the plain test name no `tls_index`. -/
def plainT : Program → List Tag → Bool
  | .instr i :: ds, g :: ts => tagPlain i g && plainT ds ts
  | .instr _ :: _, [] => false
  | _ :: ds, ts => plainT ds ts
  | [], _ => true

def groupP : List PieceW → Program → List (List (List Label))
  | [], _ => []
  | (k, _, _, ts) :: ps, ds => labsP (ds.take k) ts :: groupP ps (ds.drop k)

def groupL (L : LTab) : List PieceW → Program → List (List (List Label))
  | [], _ => []
  | (k, _, _, ts) :: ps, ds => labsT L (ds.take k) ts :: groupL L ps (ds.drop k)

def groupPlain : List PieceW → Program → Bool
  | [], _ => true
  | (k, _, _, ts) :: ps, ds => plainT (ds.take k) ts && groupPlain ps (ds.drop k)

def LTab.Clean (L : LTab) : Prop := ∀ j l a, L.get j = some (l, a) → l.endsWith "@TLSLD" = false

/-- From the directive `d`, the size `m` and the byte `u` on, main's matcher accepts the bytes, and no instruction names a `tls_index`. -/
def From (C : Ctx) (o z : Nat) (L : LTab) (lk : Nat → Option Nat) (va : Nat) (ds : Program) (ns : List Nat) (d m u : Nat) : Prop :=
  ∀ (bs : ByteArray) (adr : Label → Option Nat), Rd.of bs = winAt C.t o z → (∀ l, adr l = lk (labelKey l)) → L.At adr →
    Match bs va adr (fun _ ↦ false) (ds.drop d) (ns.drop m) u z ∧ (L.Clean → noIndex (ds.drop d) = true)

end

public section

variable {C : Ctx} {o z va : Nat} {L : LTab} {lk : Nat → Option Nat} {ds : Program} {ns : List Nat}

theorem idxNum_key : labelKey "@TLSLD" = idxNum := by decide +kernel

theorem KTab.clean_ok : ∀ {K : KTab}, K.clean = true → K.labels.Clean
  | .nil, _, _, _, _, h => by cases h
  | .node j k a x y, h, i, l, b, e => by
    unfold KTab.clean at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    unfold KTab.labels LTab.get at e
    cases e1 : Nat.beq i j with
    | true =>
      rw [e1] at e
      cases e
      exact noEnd_sound h1 (key_strK h0) idxNum_key
    | false =>
      rw [e1, Bool.cond_false] at e
      cases e2 : Nat.blt i j with
      | true => rw [e2] at e; exact clean_ok h2 _ _ _ e
      | false => rw [e2] at e; exact clean_ok h3 _ _ _ e

theorem tag_idx (hL : L.Clean) {i : Instr} {g : Tag} (h : tagIn i g = tagLab L i g) (hp : tagPlain i g = true) : notIdx i = true := by
  have key : ∀ j, instrLabels i = ((L.get j).map (·.1)).toList → notIdx i = true := fun j h ↦ by
    unfold notIdx
    rw [h]
    cases e : L.get j with
    | none => rfl
    | some p =>
      show (!([p.1] : List Label).any (·.endsWith "@TLSLD")) = true
      rw [List.any_cons, hL j p.1 p.2 e]
      rfl
  cases g with
  | p f => unfold notIdx; rw [quiet_ok hp]; rfl
  | b f j | c f j | m f j g k => exact key j h
  | s f => exact hp

theorem noIndex_of (hL : L.Clean) : ∀ {ds : Program} {ts : List Tag}, labsP ds ts = labsT L ds ts → plainT ds ts = true → noIndex ds = true
  | [], _, _, _ => rfl
  | d :: ds, ts, h, hp => by
    have other : (∀ i, d ≠ .instr i) → labsP (d :: ds) ts = labsP ds ts ∧ labsT L (d :: ds) ts = labsT L ds ts ∧ plainT (d :: ds) ts = plainT ds ts ∧
        noIndex (d :: ds) = noIndex ds := fun hd ↦ by
      cases d with
      | instr i => exact (hd i rfl).elim
      | _ => exact ⟨rfl, rfl, rfl, rfl⟩
    by_cases hd : ∃ i, d = .instr i
    · obtain ⟨i, rfl⟩ := hd
      cases ts with
      | nil => cases hp
      | cons g ts =>
        obtain ⟨h1, h2⟩ := List.cons.inj h
        obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp hp
        exact Bool.and_eq_true_iff.mpr ⟨tag_idx hL h1 h3, noIndex_of hL h2 h4⟩
    · obtain ⟨e1, e2, e3, e4⟩ := other fun i e ↦ hd ⟨i, e⟩
      rw [e1, e2] at h
      rw [e3] at hp
      rw [e4]
      exact noIndex_of hL h hp

namespace From

theorem last {d m : Nat} (h : ((ds.drop d).isEmpty && (ns.drop m).isEmpty) = true) : From C o z L lk va ds ns d m z := fun _ _ _ _ _ ↦ by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rw [h.1, h.2]
  exact ⟨.nil _, fun _ ↦ rfl⟩

theorem step {ts : List Tag} {d m k n u w : Nat}
    (h1 : (force (numN C.t (o + u) (w - u)) fun X ↦ buildM L lk (fun _ ↦ false) (winAt C.t o z) va X u ((ds.drop d).take k) ((ns.drop m).take n) ts u w) =
      (ds.drop d).take k)
    (hi : labsP ((ds.drop d).take k) ts = labsT L ((ds.drop d).take k) ts) (hp : plainT ((ds.drop d).take k) ts = true)
    (hs : (Nat.ble u w && Nat.ble (w - u) 1024 && Nat.ble w z) = true) (h : From C o z L lk va ds ns (d + k) (m + n) w) :
    From C o z L lk va ds ns d m u := fun bs adr hr hk hL ↦ by
  simp only [Bool.and_eq_true, Nat.ble_eq] at hs
  rw [force_eq] at h1
  obtain ⟨h2, h3⟩ := h bs adr hr hk hL
  have := (buildM_ok hr hk hL hs.1.2 rfl (Nat.le_refl u) (by omega) hs.2 h1).2.append h2
  refine ⟨by rwa [← List.drop_drop, ← List.drop_drop, List.take_append_drop, List.take_append_drop] at this, fun hc ↦ ?_⟩
  rw [← List.take_append_drop k (ds.drop d), List.drop_drop]
  unfold noIndex at h3 ⊢
  rw [List.all_append, h3 hc, Bool.and_true]
  exact noIndex_of hc hi hp

theorem group {d' m' w' : Nat} (h : From C o z L lk va ds ns d' m' w') : ∀ {ps : List PieceW} {d m u : Nat},
    groupM C.t o z L lk va ps (ds.drop d) (ns.drop m) u = groupD ps (ds.drop d) → groupP ps (ds.drop d) = groupL L ps (ds.drop d) →
      (groupPlain ps (ds.drop d) && groupFit z d' m' w' ps d m u) = true → From C o z L lk va ds ns d m u
  | [], d, m, u, _, _, hf => by
    simp only [groupPlain, groupFit, Bool.true_and, Bool.and_eq_true, Nat.beq_eq] at hf
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
    exact h
  | (k, n, w, ts) :: ps, d, m, u, he, hi, hf => by
    rw [groupPlain, groupFit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
    rw [groupM, groupD, List.cons.injEq, List.drop_drop, List.drop_drop] at he
    rw [groupP, groupL, List.cons.injEq, List.drop_drop] at hi
    rw [List.drop_drop] at hf
    exact step he.1 hi.1 hf.1.1 hf.2.1 (group h he.2 hi.2 (Bool.and_eq_true_iff.mpr ⟨hf.1.2, hf.2.2⟩))

/-- **A group in one evaluation**, so that the kernel walks to its first directive only once. -/
theorem all {d' m' w' : Nat} (h : From C o z L lk va ds ns d' m' w') {ps : List PieceW} {d m u : Nat}
    (e : (groupM C.t o z L lk va ps (ds.drop d) (ns.drop m) u, groupP ps (ds.drop d), groupPlain ps (ds.drop d) && groupFit z d' m' w' ps d m u) =
      (groupD ps (ds.drop d), groupL L ps (ds.drop d), true)) : From C o z L lk va ds ns d m u :=
  have ⟨h1, h2⟩ := Prod.mk.inj e
  have ⟨h2, h3⟩ := Prod.mk.inj h2
  group h h1 h2 h3

variable {f : File} {adr : Label → Option Nat} {bs : ByteArray}

/-- **A stretch without a thread-local access**, `n` bytes at `off` in the range of `k` bytes that is `bs`. -/
theorem code (hf : FileTab f C) (hk : ∀ l, adr l = lk (labelKey l)) {k p off n v q : Nat} {K : KTab} (hs : f.vaddrToSlice va k = some bs)
    (hc : codeAt C va k = some p) (h : From C q n L lk v ds ns 0 0 0) (hT : (K.atK lk && K.clean) = true) (hL : K.labels = L) (h1 : codeAt C v n = some q)
    (h2 : (Nat.beq v (va + off) && Nat.beq q (p + off) && Nat.ble (off + n) k && Nat.beq ns.sum n) = true) : CodeAt bs va adr off ds ns := by
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h2
  obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := h2
  obtain ⟨hT, hN⟩ := Bool.and_eq_true_iff.mp hT
  obtain ⟨bs', _, e1, e2⟩ := slice_of_match hf h1 fun bs' hr ↦ (h bs' adr hr hk (hL ▸ KTab.atK_ok hk hT)).1
  have h5 : noIndex (ds.drop 0) = true := by
    obtain ⟨-, -, e3⟩ := codeAt_ok hf h1
    exact (h _ adr (slice_rd hf e3) hk (hL ▸ KTab.atK_ok hk hT)).2 (hL ▸ KTab.clean_ok hN)
  refine .main h5 ?_
  obtain rfl := Option.some.inj ((codeAt_ok hf hc).2.1.symm.trans hs)
  obtain rfl := Option.some.inj ((codeAt_ok hf h1).2.1.symm.trans e1)
  rw [h4, ByteArray.extract_extract, show min (p + (off + n)) (p + k) = p + off + n by omega]
  exact e2

end From

variable {f : File} {adr : Label → Option Nat} {bs : ByteArray}

/-- **A stretch, a thread-local access and the rest.** -/
theorem CodeAt.two (hf : FileTab f C) {k p off w : Nat} {es : Program} {ms : List Nat} {l : Label} (hs : f.vaddrToSlice va k = some bs)
    (hc : codeAt C va k = some p) (h : CodeAt bs va adr off ds ns) (hl : l.endsWith "@TLSLD" = true)
    (hb : (Nat.beq (off + ns.sum + 12) w && Nat.ble w k && bytesK C.t (p + (off + ns.sum)) relaxedBytes) = true) (r : CodeAt bs va adr w es ms) :
    CodeAt bs va adr off (ds ++ accessPair l ++ es) (ns ++ 7 :: 5 :: ms) := by
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hb
  obtain ⟨⟨rfl, h5⟩, h6⟩ := hb
  refine .pair h hl ?_ r
  obtain ⟨-, q1, q2⟩ := codeAt_ok hf hc
  obtain rfl := Option.some.inj (q1.symm.trans hs)
  rw [ByteArray.extract_extract, show min (p + (off + ns.sum + 12)) (p + k) = p + (off + ns.sum) + 12 by omega,
    hf.extract_eq (o := p + (off + ns.sum)) (k := 12) (by omega)]
  exact bytesK_eq h6

/-- **The code of a section from its stretches.** -/
theorem SecCode.of_text (hf : FileTab f C) {k p : Nat} {P : Program} {sz : List Nat} (hr : ((C.rels.hit va k).isEmpty && Nat.beq ns.sum k) = true)
    (hc : codeAt C va k = some p) (h : ∀ bs, f.vaddrToSlice va k = some bs → CodeAt bs va adr 0 P ns) (hp : P = ds) (hz : instrSizeList ds ns = sz) :
    SecCode f adr ⟨va, ds, sz, k⟩ := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨q1, q2, _⟩ := codeAt_ok hf hc
  exact ⟨q1, hf.free_of h1, _, ns, q2, hp ▸ h _ q2, Nat.eq_of_beq_eq_true h2, hz⟩

end

#guard_axioms noIndex_of
#guard_axioms From.group
#guard_axioms From.code
#guard_axioms CodeAt.two
#guard_axioms SecCode.of_text

end ProverAsm.Runtime.X64
