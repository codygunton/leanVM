import ProverAsm.Wave0.Cert.Lookup
import ProverAsm.Wave0.Cert.Reader
import Elf.X64.Linear

/-!
# One pass over a function's directives, for all the checks that walk its code

`goF` runs `n` directives on a reader. It does what the checker's four walks do: the matcher (`matchX64Program`), the
external edges (`x64FuncExtEdgesCheck`), the relaxed thread-local pairs (`walk`, P.02's `tlsWalk`) and the labels
(`x64ProgramLabels`). `Reach` says how far the four have come; `Reach.step` adds one certificate, `Reach.done` ends them.
The certificates hold for every lookup that agrees with the function's own table `refs` of the labels it names
(`ovL`, `ovA`, `ovX`), so they use neither the pinned lists nor the other functions.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

#reader_copy matchX64Program
#reader_copy x64RelaxedTlsSize?
#reader_copy checkNopPadding
#reader_copy decodeX64Instr
#reader_copy x64InstrExtEdgeCheck
#reader_copy x64RelaxedTlsAt

namespace P
export R.NativeRustc.Binary.X64 (matchX64Program x64RelaxedTlsSize? checkNopPadding decodeX64Instr x64RelaxedTlsAt
  matchX64Program_eq x64RelaxedTlsSize?_eq checkNopPadding_eq decodeX64Instr_eq x64RelaxedTlsAt_eq)
export R.NativeRustcX64.BinaryBridge (x64InstrExtEdgeCheck x64InstrExtEdgeCheck_eq)
end P

/-- The next directive calls `__tls_get_addr` (P.02's `tlsCallNext`). -/
def callNext : Program → Bool
  | .instr c :: _ => x64IsTlsGetAddrCall c
  | _ => false

/-- P.02's `tlsWalk`, for a test `q` of the bytes at an address. -/
def walk (q : Nat → Bool) : Nat → Program → List Nat → Bool
  | _, [], _ => true
  | a, .label _ :: ds, szs => walk q a ds szs
  | a, .align _ _ :: ds, s :: szs => walk q (a + s) ds szs
  | a, .instr _ :: ds, s :: szs => (!callNext ds || q a) && walk q (a + s) ds szs
  | _, _, _ => false

/-- What the walks read: the function's bytes, a window of 12 bytes at an offset, the address, the lookups. -/
structure Ctx where
  r : Rd
  r12 : Nat → Rd
  va : Nat
  lk : Label → Option Nat
  ae : Label → Bool
  xt : Label → Option Nat

/-! The kernel's fast arithmetic works on closed terms only, and the lookups hold free variables. So `sizeG` and `goG` take
the bytes and the address apart from the lookups; `sizeAt` and `goF` are the same functions on a `Ctx`. -/

section
variable (r : Rd) (r12 : Nat → Rd) (va : Nat) (lk : Label → Option Nat) (ae : Label → Bool) (xt : Label → Option Nat)

/-- The size of the instruction `e` at `off`, if it passes. -/
noncomputable def sizeG (off : Nat) (e : Instr) (ds : Program) : Option Nat :=
  if callNext ds && !(Nat.ble (off + 12) r.size && P.x64RelaxedTlsAt (r12 off) 0) then none else
  match P.x64RelaxedTlsSize? r off e ds with
  | some len => some len
  | none =>
    match P.decodeX64Instr r off (va + off) with
    | .error _ => none
    | .ok (d, len) =>
      if len == 0 then none else
      if !x64InstrMatches e d (va + off) (va + off + len) lk ae then none else
      match P.x64InstrExtEdgeCheck r off (va + off) (va + off + len) lk xt ae e with
      | .error _ => none
      | .ok _ => some len

def padG (off al : Nat) : Nat := (al - ((va + off) % al)) % al

/-- A directive's size in front of a result. -/
def push (len : Nat) (x : Option (Nat × List Nat × List (Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat)) :=
  x.map fun p => (p.1, len :: p.2.1, p.2.2)

/-- `f n`, with `n` evaluated first: the kernel then passes a literal on, not a sum that grows with each step. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- The offset after `n` directives, their sizes, and the keys and addresses of their labels. -/
noncomputable def goG : Nat → Nat → Program → Option (Nat × List Nat × List (Nat × Nat))
  | 0, off, _ => some (off, [], [])
  | n + 1, off, .label l :: ds => (goG n off ds).map fun p => (p.1, p.2.1, (labelKey l, va + off) :: p.2.2)
  | n + 1, off, .align al (some 0x90) :: ds =>
    if al == 0 then none else
    if padG va off al == 0 || !P.checkNopPadding r off (padG va off al) then none else
      push (padG va off al) (force (off + padG va off al) fun o => goG n o ds)
  | n + 1, off, .instr e :: ds =>
    match sizeG r r12 va lk ae xt off e ds with
    | none => none
    | some len => push len (force (off + len) fun o => goG n o ds)
  | _ + 1, _, _ => none

end

noncomputable abbrev sizeAt (c : Ctx) : Nat → Instr → Program → Option Nat := sizeG c.r c.r12 c.va c.lk c.ae c.xt

abbrev padAt (c : Ctx) : Nat → Nat → Nat := padG c.va

noncomputable abbrev goF (c : Ctx) : Nat → Nat → Program → Option (Nat × List Nat × List (Nat × Nat)) :=
  goG c.r c.r12 c.va c.lk c.ae c.xt

theorem push_eq {len : Nat} {x : Option (Nat × List Nat × List (Nat × Nat))} {o : Nat} {ss : List Nat}
    {ls : List (Nat × Nat)} (h : push len x = some (o, ss, ls)) : ∃ ss', ss = len :: ss' ∧ x = some (o, ss', ls) := by
  obtain ⟨⟨o', s', l'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2
  exact ⟨s', rfl, h1⟩

/-- The cases of a successful run of one directive more. -/
theorem goF_cases {c : Ctx} {n off : Nat} {ds : Program} {o : Nat} {ss : List Nat} {ls : List (Nat × Nat)}
    (h : goF c (n + 1) off ds = some (o, ss, ls)) :
    (∃ l ds' ls', ds = .label l :: ds' ∧ ls = (labelKey l, c.va + off) :: ls' ∧ goF c n off ds' = some (o, ss, ls')) ∨
    (∃ al ds' ss', ds = .align al (some 0x90) :: ds' ∧ ss = padAt c off al :: ss' ∧ (al == 0) = false ∧
      (padAt c off al == 0 || !P.checkNopPadding c.r off (padAt c off al)) = false ∧
      goF c n (off + padAt c off al) ds' = some (o, ss', ls)) ∨
    ∃ e ds' len ss', ds = .instr e :: ds' ∧ ss = len :: ss' ∧ sizeAt c off e ds' = some len ∧
      goF c n (off + len) ds' = some (o, ss', ls) := by
  unfold goG at h
  simp only [force_eq] at h
  split at h
  · cases ‹_ + 1 = 0›
  · rename_i n' off' l ds' hn
    cases hn
    obtain ⟨⟨o', s', l'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact .inl ⟨l, ds', l', rfl, rfl, h1⟩
  · rename_i n' off' al ds' hn
    cases hn
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2
        obtain ⟨ss', rfl, h3⟩ := push_eq h
        exact .inr (.inl ⟨al, ds', ss', rfl, rfl, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3⟩)
  · rename_i n' off' e ds' hn
    cases hn
    split at h
    · cases h
    · rename_i len hl
      obtain ⟨ss', rfl, h3⟩ := push_eq h
      exact .inr (.inr ⟨e, ds', len, ss', rfl, rfl, hl, h3⟩)
  · cases h

/-- What an accepted instruction gives. -/
theorem sizeAt_cases {c : Ctx} {off : Nat} {e : Instr} {ds : Program} {len : Nat} (h : sizeAt c off e ds = some len) :
    (callNext ds = true → Nat.ble (off + 12) c.r.size = true ∧ P.x64RelaxedTlsAt (c.r12 off) 0 = true) ∧
    (P.x64RelaxedTlsSize? c.r off e ds = some len ∨
      P.x64RelaxedTlsSize? c.r off e ds = none ∧ ∃ d, P.decodeX64Instr c.r off (c.va + off) = .ok (d, len) ∧
        (len == 0) = false ∧ x64InstrMatches e d (c.va + off) (c.va + off + len) c.lk c.ae = true ∧
        P.x64InstrExtEdgeCheck c.r off (c.va + off) (c.va + off + len) c.lk c.xt c.ae e = .ok ()) := by
  unfold sizeAt sizeG at h
  split at h
  · cases h
  rename_i h0
  refine ⟨fun hc => ?_, ?_⟩
  · rw [hc, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h0
    exact h0
  split at h
  · rename_i l hl
    cases h
    exact .inl hl
  · rename_i hl
    refine .inr ⟨hl, ?_⟩
    split at h
    · cases h
    · rename_i d l hd
      split at h
      · cases h
      rename_i h1
      split at h
      · cases h
      rename_i h2
      split at h
      · cases h
      · rename_i u hx
        cases h
        exact ⟨d, hd, Bool.eq_false_iff.mpr h1, by simpa using h2, hx⟩

section
variable {c : Ctx} {s : ByteArray}

theorem goF_match (hr : Rd.of s = c.r) : ∀ {n off : Nat} {ds : Program} {o : Nat} {ss : List Nat} {ls : List (Nat × Nat)},
    goF c n off ds = some (o, ss, ls) → ∀ idx acc, matchX64Program.go s c.va c.lk c.ae off idx acc ds =
      matchX64Program.go s c.va c.lk c.ae o (idx + n) (ss.reverse ++ acc) (ds.drop n) := by
  intro n
  induction n with
  | zero =>
    intro off ds o ss ls h idx acc
    simp only [goF, goG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro off ds o ss ls h idx acc
    have fin : ∀ {len : Nat} {ds' : Program} {ss' : List Nat}, goF c n (off + len) ds' = some (o, ss', ls) →
        matchX64Program.go s c.va c.lk c.ae (off + len) (idx + 1) (len :: acc) ds' =
          matchX64Program.go s c.va c.lk c.ae o (idx + (n + 1)) ((len :: ss').reverse ++ acc) (ds'.drop n) := by
      intro len ds' ss' h
      rw [ih h (idx + 1) (len :: acc), List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 n]
      rfl
    have hg := goF_cases h
    clear h
    rcases hg with ⟨l, ds', ls', rfl, rfl, h⟩ | ⟨al, ds', ss', rfl, rfl, h1, h2, h⟩ | ⟨e, ds', len, ss', rfl, rfl, hl, h⟩
    · rw [matchX64Program.go, ih h (idx + 1) acc, Nat.add_assoc, Nat.add_comm 1 n]
      rfl
    · rw [← hr, ← P.checkNopPadding_eq] at h2
      rw [matchX64Program.go]
      unfold padAt padG at h2 h ⊢
      simp only [h1, h2, bind, Except.bind, Bool.false_eq_true, ite_false]
      exact fin h
    · rw [matchX64Program.go]
      obtain ⟨-, hl | ⟨hl, d, hd, h1, h2, -⟩⟩ := sizeAt_cases hl
      · rw [← hr, ← P.x64RelaxedTlsSize?_eq] at hl
        simp only [hl]
        exact fin h
      · rw [← hr, ← P.x64RelaxedTlsSize?_eq] at hl
        rw [← hr, ← P.decodeX64Instr_eq] at hd
        simp only [hl, hd, h1, h2, bind, Except.bind, Bool.not_true, Bool.false_eq_true, ite_false]
        exact fin h

theorem goF_ext (hr : Rd.of s = c.r) : ∀ {n off : Nat} {ds : Program} {o : Nat} {ss : List Nat} {ls : List (Nat × Nat)},
    goF c n off ds = some (o, ss, ls) → ∀ rest, x64FuncExtEdgesCheck.go s c.va c.lk c.xt c.ae off ds (ss ++ rest) =
      x64FuncExtEdgesCheck.go s c.va c.lk c.xt c.ae o (ds.drop n) rest := by
  intro n
  induction n with
  | zero =>
    intro off ds o ss ls h rest
    simp only [goF, goG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro off ds o ss ls h rest
    have hg := goF_cases h
    clear h
    rcases hg with ⟨l, ds', ls', rfl, rfl, h⟩ | ⟨al, ds', ss', rfl, rfl, h1, h2, h⟩ | ⟨e, ds', len, ss', rfl, rfl, hl, h⟩
    · rw [x64FuncExtEdgesCheck.go, ih h rest]
      rfl
    · rw [List.cons_append, x64FuncExtEdgesCheck.go, ih h rest]
      rfl
    · rw [List.cons_append, x64FuncExtEdgesCheck.go]
      obtain ⟨-, hl | ⟨hl, d, -, -, -, hx⟩⟩ := sizeAt_cases hl
      · rw [← hr, ← P.x64RelaxedTlsSize?_eq] at hl
        simp only [hl, Option.isNone_some, Bool.false_eq_true, ite_false, bind, Except.bind]
        exact ih h rest
      · rw [← hr, ← P.x64RelaxedTlsSize?_eq] at hl
        rw [← hr, ← P.x64InstrExtEdgeCheck_eq] at hx
        simp only [hl, Option.isNone_none, ite_true, hx, bind, Except.bind]
        exact ih h rest

theorem goF_walk {q : Nat → Bool} (hq : ∀ off, Nat.ble (off + 12) c.r.size = true →
    P.x64RelaxedTlsAt (c.r12 off) 0 = true → q (c.va + off) = true) :
    ∀ {n off : Nat} {ds : Program} {o : Nat} {ss : List Nat} {ls : List (Nat × Nat)}, goF c n off ds = some (o, ss, ls) →
      ∀ rest, walk q (c.va + off) ds (ss ++ rest) = walk q (c.va + o) (ds.drop n) rest := by
  intro n
  induction n with
  | zero =>
    intro off ds o ss ls h rest
    simp only [goF, goG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro off ds o ss ls h rest
    have hg := goF_cases h
    clear h
    rcases hg with ⟨l, ds', ls', rfl, rfl, h⟩ | ⟨al, ds', ss', rfl, rfl, h1, h2, h⟩ | ⟨e, ds', len, ss', rfl, rfl, hl, h⟩
    · rw [walk, ih h rest]
      rfl
    · rw [List.cons_append, walk, Nat.add_assoc, ih h rest]
      rfl
    · have h0 := (sizeAt_cases hl).1
      rw [List.cons_append, walk, Nat.add_assoc, ih h rest]
      cases hc : callNext ds' with
      | false => rfl
      | true => rw [hq off (h0 hc).1 (h0 hc).2]; rfl

/-- A table's entry by its key. -/
def byKey (p : Label × Nat) : Nat × Nat := (labelKey p.1, p.2)

theorem goF_labels : ∀ {n off : Nat} {ds : Program} {o : Nat} {ss : List Nat} {ls : List (Nat × Nat)},
    goF c n off ds = some (o, ss, ls) → ∀ rest, (x64ProgramLabels (c.va + off) ds (ss ++ rest)).map byKey =
      ls ++ (x64ProgramLabels (c.va + o) (ds.drop n) rest).map byKey := by
  intro n
  induction n with
  | zero =>
    intro off ds o ss ls h rest
    simp only [goF, goG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro off ds o ss ls h rest
    have hg := goF_cases h
    clear h
    rcases hg with ⟨l, ds', ls', rfl, rfl, h⟩ | ⟨al, ds', ss', rfl, rfl, h1, h2, h⟩ | ⟨e, ds', len, ss', rfl, rfl, hl, h⟩
    · rw [x64ProgramLabels, List.map_cons, ih h rest]
      rfl
    · rw [List.cons_append, x64ProgramLabels, Nat.add_assoc, ih h rest]
      rfl
    · rw [List.cons_append, x64ProgramLabels, Nat.add_assoc, ih h rest]
      rfl

theorem relaxed_pos {bs : ByteArray} {off : Nat} {e : Instr} {ds : Program} {len : Nat}
    (h : x64RelaxedTlsSize? bs off e ds = some len) : 0 < len := by
  unfold x64RelaxedTlsSize? at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

/-- The bytes that the directives take under the sizes `szs`. -/
def codeSum (ds : Program) (szs : List Nat) : Nat := (ds.zipWith directiveBytes (instrSizeList ds szs)).sum

theorem goF_sum (hr : Rd.of s = c.r) : ∀ {n off : Nat} {ds : Program} {o : Nat} {ss : List Nat} {ls : List (Nat × Nat)},
    goF c n off ds = some (o, ss, ls) → ∀ rest, codeSum ds (ss ++ rest) = ss.sum + codeSum (ds.drop n) rest := by
  intro n
  induction n with
  | zero =>
    intro off ds o ss ls h rest
    simp only [goF, goG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro off ds o ss ls h rest
    have hlab : ∀ l (ds' : Program) (szs : List Nat), codeSum (.label l :: ds') szs = codeSum ds' szs := by
      intro l ds' szs
      cases szs <;> simp [codeSum, instrSizeList, sizedByLayout, directiveBytes]
    have hg := goF_cases h
    clear h
    rcases hg with ⟨l, ds', ls', rfl, rfl, h⟩ | ⟨al, ds', ss', rfl, rfl, h1, h2, h⟩ | ⟨e, ds', len, ss', rfl, rfl, hl, h⟩
    · rw [hlab, ih h rest]
      rfl
    · have hp : 1 ≤ padAt c off al := by
        rw [Bool.or_eq_false_iff] at h2
        have : padAt c off al ≠ 0 := by simpa using h2.1
        omega
      have ih := ih h rest
      unfold codeSum at ih ⊢
      simp only [List.cons_append, instrSizeList, sizedByLayout, ite_true, List.zipWith_cons_cons, List.sum_cons,
        directiveBytes, List.drop_succ_cons, ih]
      omega
    · have hp : 1 ≤ len := by
        obtain ⟨-, hl | ⟨-, d, -, h1, -⟩⟩ := sizeAt_cases hl
        · rw [← hr, ← P.x64RelaxedTlsSize?_eq] at hl
          exact relaxed_pos hl
        · have : len ≠ 0 := by simpa using h1
          omega
      have ih := ih h rest
      unfold codeSum at ih ⊢
      simp only [List.cons_append, instrSizeList, sizedByLayout, ite_true, List.zipWith_cons_cons, List.sum_cons,
        directiveBytes, List.drop_succ_cons, ih]
      omega

/-- The walks of `prog` have passed `i` directives: they are at `off`, the sizes so far are `ss`, the labels `ls`. -/
structure Reach (c : Ctx) (s : ByteArray) (q : Nat → Bool) (prog : Program) (i off : Nat) (ss : List Nat)
    (ls : List (Nat × Nat)) : Prop where
  matched : matchX64Program s c.va prog c.lk c.ae = matchX64Program.go s c.va c.lk c.ae off i ss.reverse (prog.drop i)
  ext : ∀ rest, x64FuncExtEdgesCheck s c.va prog (ss ++ rest) c.lk c.xt c.ae =
    x64FuncExtEdgesCheck.go s c.va c.lk c.xt c.ae off (prog.drop i) rest
  walked : ∀ rest, walk q c.va prog (ss ++ rest) = walk q (c.va + off) (prog.drop i) rest
  labels : ∀ rest, (x64ProgramLabels c.va prog (ss ++ rest)).map byKey =
    ls ++ (x64ProgramLabels (c.va + off) (prog.drop i) rest).map byKey
  sum : ∀ rest, codeSum prog (ss ++ rest) = ss.sum + codeSum (prog.drop i) rest

theorem Reach.zero {q : Nat → Bool} {prog : Program} : Reach c s q prog 0 0 [] [] where
  matched := rfl
  ext _ := rfl
  walked _ := rfl
  labels _ := rfl
  sum _ := by simp

def pairsEq : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && pairsEq as bs
  | _, _ => false

theorem pairsEq_eq : ∀ {a b : List (Nat × Nat)}, pairsEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [pairsEq, Bool.and_eq_true] at h
    rw [show a = b from Prod.ext (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2), pairsEq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def natsEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && natsEq as bs
  | _, _ => false

theorem natsEq_eq : ∀ {a b : List Nat}, natsEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [natsEq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, natsEq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- One certificate: `n` directives from the directive `i` at `off` end at `o` with these sizes and labels. -/
noncomputable def pieceG (r : Rd) (r12 : Nat → Rd) (va : Nat) (lk : Label → Option Nat) (ae : Label → Bool)
    (xt : Label → Option Nat) (prog : Program) (i n off o : Nat) (szs : List Nat) (ls : List (Nat × Nat)) : Bool :=
  match goG r r12 va lk ae xt n off (prog.drop i) with
  | some p => Nat.beq p.1 o && natsEq p.2.1 szs && pairsEq p.2.2 ls
  | none => false

theorem Reach.step {q : Nat → Bool} {prog : Program} {i off : Nat} {ss : List Nat} {ls : List (Nat × Nat)}
    (hr : Rd.of s = c.r) (hq : ∀ off, Nat.ble (off + 12) c.r.size = true →
      P.x64RelaxedTlsAt (c.r12 off) 0 = true → q (c.va + off) = true)
    (h : Reach c s q prog i off ss ls) {n o j : Nat} {szs : List Nat} {ls' : List (Nat × Nat)}
    (hp : pieceG c.r c.r12 c.va c.lk c.ae c.xt prog i n off o szs ls' = true) (hj : i + n = j) : Reach c s q prog j o (ss ++ szs) (ls ++ ls') := by
  subst hj
  unfold pieceG at hp
  split at hp
  swap
  · cases hp
  rename_i p e
  simp only [Bool.and_eq_true] at hp
  have e' : goF c n off (prog.drop i) = some (o, szs, ls') := by
    refine e.trans ?_
    rw [← Nat.eq_of_beq_eq_true hp.1.1, ← natsEq_eq hp.1.2, ← pairsEq_eq hp.2]
  constructor
  · rw [h.matched, goF_match hr e' i ss.reverse, List.drop_drop, List.reverse_append]
  · intro rest
    rw [List.append_assoc, h.ext, goF_ext hr e' rest, List.drop_drop]
  · intro rest
    rw [List.append_assoc, h.walked, goF_walk hq e' rest, List.drop_drop]
  · intro rest
    rw [List.append_assoc, h.labels, goF_labels e' rest, List.drop_drop, List.append_assoc]
  · intro rest
    rw [List.append_assoc, h.sum, goF_sum hr e' rest, List.drop_drop, List.sum_append, Nat.add_assoc]

/-- The program has at most `i` directives. -/
def lenOk (prog : Program) (i : Nat) : Bool := Nat.ble prog.length i

/-- **What the walks give of the whole function.** -/
structure FnOk (c : Ctx) (s : ByteArray) (q : Nat → Bool) (prog : Program) (szs : List Nat) (ls : List (Nat × Nat)) :
    Prop where
  matched : matchX64Program s c.va prog c.lk c.ae = .ok szs
  ext : x64FuncExtEdgesCheck s c.va prog szs c.lk c.xt c.ae = .ok ()
  walked : walk q c.va prog szs = true
  labels : (x64ProgramLabels c.va prog szs).map byKey = ls
  sum : codeSum prog szs = szs.sum

theorem Reach.done {q : Nat → Bool} {prog : Program} {i off : Nat} {ss szs : List Nat} {ls : List (Nat × Nat)}
    (h : Reach c s q prog i off ss ls) (hi : lenOk prog i = true) (ho : off = s.size) (hs : natsEq ss szs = true) :
    FnOk c s q prog szs ls := by
  obtain rfl := natsEq_eq hs
  have hd : prog.drop i = [] := List.drop_eq_nil_of_le (Nat.ble_eq.mp hi)
  have h1 := h.ext []
  have h2 := h.walked []
  have h3 := h.labels []
  have h4 := h.sum []
  rw [List.append_nil, hd] at h1 h2 h3 h4
  constructor
  · rw [h.matched, hd, matchX64Program.go, ho]
    simp [pure, Except.pure]
  · rw [h1, x64FuncExtEdgesCheck.go]
    rfl
  · rw [h2, walk]
  · rw [h3]
    simp [x64ProgramLabels]
  · rw [h4]
    simp [codeSum]

end

/-! ## The lookups of one function -/

/-- `refs` has, for each label the function names, `(0, address)` if it is placed, and `(1, x)` if it is external, `x` its
address in `.symtab` plus 1, or `0`. -/
def ovL (refs : KTree) (g : Label → Option Nat) (l : Label) : Option Nat :=
  match refs.get (labelKey l) with
  | some (0, a) => some a
  | some (_ + 1, _) => none
  | none => g l

def ovA (refs : KTree) (g : Label → Bool) (l : Label) : Bool :=
  match refs.get (labelKey l) with
  | some (0, _) => g l
  | some (_ + 1, _) => true
  | none => g l

def ovX (refs : KTree) (g : Label → Option Nat) (l : Label) : Option Nat :=
  match refs.get (labelKey l) with
  | some (0, _) => g l
  | some (_ + 1, 0) => none
  | some (_ + 1, a + 1) => some a
  | none => g l

end Wave0.Cert
