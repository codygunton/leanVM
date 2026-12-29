import ProverAsm.Wave0.Cert.Fn
import ProverAsm.Wave0.Disc.Got

/-!
# The scan of one function, for the kernel

`refsOf`: what `scanX64Func` takes from one instruction, the labels as written. `go_instr`: a step of the scan is `refsOf`
put in front of its lists; the calls it finds are not described (the search has each function's address before it scans).
`scanG` runs `n` directives on a reader; `Scanned` joins such runs, and `Scanned.done` gives the trusted
`scanX64Func`. No lookup occurs: a certificate rests on the image's bytes and the function's code alone.
-/

namespace Wave0.Disc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert

abbrev Refs := List (Label × Nat)

/-- A slot operand's label as written, with the slot's address. -/
def gotLbl (np : Nat) (a1 a2 : AddrExpr) : Option (Label × Nat) :=
  match a1.base, a2.base, a1.disp, a2.disp with
  | some .rip, some .rip, .sub (.label l) .after_current_instruction, .int64 d
  | some .rip, some .rip, .label l, .int64 d => some (l, (Int64.ofNat np + d).toBitVec.toNat)
  | _, _, _, _ => none

/-- The slots among the operands with a label. -/
def gotOf (l : Refs) : Refs := l.filterMap fun p => (gotSymOf? p.1).map fun s => (s, p.2)

theorem extract_got (np : Nat) (a1 a2 : AddrExpr) : (extractGotAddrRef np a1 a2).toList = gotOf (gotLbl np a1 a2).toList := by
  unfold extractGotAddrRef gotLbl gotOf
  split
  · rename_i l d h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
    cases gotSymOf? l <;> rfl
  · rename_i l d h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
    cases gotSymOf? l <;> rfl
  · split
    all_goals first | rfl | (exfalso; simp_all)

def rmR {w1 w2 : Width} (np : Nat) (x1 : RegOrMem w1) (x2 : RegOrMem w2) : Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .mem a1, .mem a2 => (gotLbl np a1 a2, extractRipAddrRef np a1 a2)
  | _, _ => (none, none)

def opR {w1 w2 : Width} (np : Nat) (x1 : Operand w1) (x2 : Operand w2) : Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .regOrMem r1, .regOrMem r2 => rmR np r1 r2
  | _, _ => (none, none)

theorem rm_eq {w1 w2 : Width} (np : Nat) (x1 : RegOrMem w1) (x2 : RegOrMem w2) :
    (extractRmRefs np x1 x2).1.toList = gotOf (rmR np x1 x2).1.toList ∧ (extractRmRefs np x1 x2).2 = (rmR np x1 x2).2 := by
  cases x1 <;> cases x2 <;> first | exact ⟨extract_got _ _ _, rfl⟩ | exact ⟨rfl, rfl⟩

theorem op_eq {w1 w2 : Width} (np : Nat) (x1 : Operand w1) (x2 : Operand w2) :
    (extractOpRefs np x1 x2).1.toList = gotOf (opR np x1 x2).1.toList ∧ (extractOpRefs np x1 x2).2 = (opR np x1 x2).2 := by
  cases x1 <;> cases x2 <;> first | exact rm_eq _ _ _ | exact ⟨rfl, rfl⟩

def two (p q : Option (Label × Nat) × Option (Label × Nat)) : Refs × Refs :=
  (p.1.toList ++ q.1.toList, p.2.toList ++ q.2.toList)

/-- The slot operands and the table references of the instruction `e`, decoded as `d`, in the order of the scan. -/
def refsOf (np : Nat) (e d : Instr) : Refs × Refs :=
  match e, d with
  | .regular _ _ (.call (.mem a1)), .regular _ _ (.call (.mem a2))
  | .regular _ _ (.jmp (.mem a1)), .regular _ _ (.jmp (.mem a2)) => ((gotLbl np a1 a2).toList, [])
  | .regular _ _ (.lea _ a1), .regular _ _ (.lea _ a2) => ([], (extractRipAddrRef np a1 a2).toList)
  | .regular _ _ (.mov o1 o2), .regular _ _ (.mov d1 d2)
  | .regular _ _ (.add o1 o2), .regular _ _ (.add d1 d2)
  | .regular _ _ (.sub o1 o2), .regular _ _ (.sub d1 d2)
  | .regular _ _ (.xor o1 o2), .regular _ _ (.xor d1 d2)
  | .regular _ _ (.or o1 o2), .regular _ _ (.or d1 d2)
  | .regular _ _ (.and o1 o2), .regular _ _ (.and d1 d2)
  | .regular _ _ (.cmp o1 o2), .regular _ _ (.cmp d1 d2) => two (rmR np o1 d1) (opR np o2 d2)
  | .regular _ _ (.movzx _ o2), .regular _ _ (.movzx _ d2)
  | .regular _ _ (.movsx _ o2), .regular _ _ (.movsx _ d2) => ([], (rmR np o2 d2).2.toList)
  | .avx _ _ op1, .avx _ _ op2 =>
    ([], ((avxMemOperands op1).zip (avxMemOperands op2)).filterMap fun x => extractRipAddrRef np x.1 x.2)
  | _, _ => ([], [])

/-! ## The bodies of the scan's cases, with the rest of the scan as `K` -/

section
variable {X : Type} (elf : File) (K : List (String × Nat) → Refs → Refs → Except String X)

/-- The scan's `recordGot`. -/
def recG (g : Option (Label × Nat)) (c : List (String × Nat)) (gs : Refs) : List (String × Nat) × Refs :=
  match g with
  | some (tgt, slotVa) =>
    let gs' := (tgt, slotVa) :: gs
    match elf.resolveGotSlot slotVa with
    | .ok tgtVa => ((tgt, tgtVa) :: c, gs')
    | .error _ => (c, gs')
  | none => (c, gs)

theorem recG_eq (g : Option (Label × Nat)) (c : List (String × Nat)) (gs : Refs) :
    ∃ c', recG elf g c gs = (c', g.toList.reverse ++ gs) := by
  unfold recG
  cases g with
  | none => exact ⟨c, rfl⟩
  | some p =>
    dsimp only
    cases elf.resolveGotSlot p.2 with
    | ok v => exact ⟨_, rfl⟩
    | error e => exact ⟨_, rfl⟩

theorem got_body (g : Option (Label × Nat)) (c : List (String × Nat)) (gs r : Refs) :
    ∃ c', (match recG elf g c gs with | (c', g') => K c' g' r) = K c' (g.toList.reverse ++ gs) r := by
  obtain ⟨c', e⟩ := recG_eq elf g c gs
  exact ⟨c', by rw [e]⟩

theorem two_body (p q : Option (Label × Nat) × Option (Label × Nat)) (c : List (String × Nat)) (gs r : Refs) :
    ∃ c', (match p with
      | (g1, r1) => match q with
        | (g2, r2) => match recG elf g1 c gs with
          | (c1, gs1) => match recG elf g2 c1 gs1 with
            | (c2, gs2) =>
              let jp := fun (_ : Unit) (r : Refs) => match r2 with
                | some x => K c2 gs2 (x :: r)
                | _ => K c2 gs2 r
              match r1 with
              | some x => jp () (x :: r)
              | _ => jp () r) = K c' ((two p q).1.reverse ++ gs) ((two p q).2.reverse ++ r) := by
  obtain ⟨g1, r1⟩ := p
  obtain ⟨g2, r2⟩ := q
  obtain ⟨c1, e1⟩ := recG_eq elf g1 c gs
  obtain ⟨c2, e2⟩ := recG_eq elf g2 c1 (g1.toList.reverse ++ gs)
  refine ⟨c2, ?_⟩
  dsimp only [two]
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  rw [List.reverse_append, List.append_assoc, List.reverse_append, List.append_assoc]
  cases r1 <;> cases r2 <;> rfl

end

theorem avx_body (np : Nat) : ∀ (l : List (AddrExpr × AddrExpr)) (r : Refs),
    (forIn l r fun x r => match extractRipAddrRef np x.1 x.2 with
      | some y => (pure (ForInStep.yield (y :: r)) : Except String _)
      | _ => pure (ForInStep.yield r)) =
      .ok ((l.filterMap fun x => extractRipAddrRef np x.1 x.2).reverse ++ r)
  | [], r => rfl
  | (a1, a2) :: l, r => by
    rw [List.forIn_cons]
    dsimp only
    cases e : extractRipAddrRef np a1 a2 with
    | none =>
      rw [List.filterMap_cons_none (by exact e)]
      exact avx_body np l r
    | some y =>
      rw [List.filterMap_cons_some (by exact e), List.reverse_cons, List.append_assoc]
      exact avx_body np l (y :: r)

section
variable {elf : File} {va : Nat} {s : ByteArray}

/-- **One instruction of the scan.** -/
theorem go_instr {off len : Nat} {z : List Nat} {c : List (String × Nat)} {g r : Refs} {e d : Instr} {ds : Program}
    (h1 : x64RelaxedTlsSize? s off e ds = none) (h2 : decodeX64Instr s off (va + off) = .ok (d, len))
    (h3 : (len == 0) = false) : ∃ c', scanX64Func.go elf va s off z c g r (.instr e :: ds) =
      scanX64Func.go elf va s (off + len) (len :: z) c' (gotOf ((refsOf (va + off + len) e d).1.reverse) ++ g)
        ((refsOf (va + off + len) e d).2.reverse ++ r) ds := by
  rw [scanX64Func.go, h1]
  dsimp only
  rw [h2]
  simp only [bind, Except.bind, h3, Bool.false_eq_true, ite_false]
  have hrev : ∀ l : Refs, gotOf l.reverse = (gotOf l).reverse := fun l => by unfold gotOf; rw [List.filterMap_reverse]
  have hgot : ∀ a1 a2 : AddrExpr, gotOf (gotLbl (va + off + len) a1 a2).toList.reverse =
      (extractGotAddrRef (va + off + len) a1 a2).toList.reverse := fun a1 a2 => by rw [hrev, extract_got]
  have htwo : ∀ {w1 w2 : Width} (o1 : RegOrMem w1) (d1 : RegOrMem w2) (o2 : Operand w1) (d2 : Operand w2),
      gotOf (two (rmR (va + off + len) o1 d1) (opR (va + off + len) o2 d2)).1.reverse =
        (two (extractRmRefs (va + off + len) o1 d1) (extractOpRefs (va + off + len) o2 d2)).1.reverse ∧
      (two (rmR (va + off + len) o1 d1) (opR (va + off + len) o2 d2)).2 =
        (two (extractRmRefs (va + off + len) o1 d1) (extractOpRefs (va + off + len) o2 d2)).2 := by
    intro w1 w2 o1 d1 o2 d2
    unfold two
    rw [hrev, (rm_eq _ _ _).1, (rm_eq _ _ _).2, (op_eq _ _ _).1, (op_eq _ _ _).2]
    exact ⟨by unfold gotOf; rw [List.filterMap_append], rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨c', h⟩ := got_body elf (fun c g r => scanX64Func.go elf va s (off + len) (len :: z) c g r ds)
      (extractGotAddrRef (va + off + len) _ _) c g r
    refine ⟨c', h.trans ?_⟩
    rw [← hgot]
    rfl
  · obtain ⟨c', h⟩ := got_body elf (fun c g r => scanX64Func.go elf va s (off + len) (len :: z) c g r ds)
      (extractGotAddrRef (va + off + len) _ _) c g r
    refine ⟨c', h.trans ?_⟩
    rw [← hgot]
    rfl
  · refine ⟨c, ?_⟩
    unfold refsOf
    dsimp only
    cases extractRipAddrRef _ _ _ <;> rfl
  iterate 7
    · obtain ⟨c', h⟩ := two_body elf (fun c g r => scanX64Func.go elf va s (off + len) (len :: z) c g r ds)
        (extractRmRefs (va + off + len) _ _) (extractOpRefs (va + off + len) _ _) c g r
      refine ⟨c', h.trans ?_⟩
      unfold refsOf
      rw [(htwo _ _ _ _).1, (htwo _ _ _ _).2]
  iterate 2
    · refine ⟨c, ?_⟩
      unfold refsOf
      dsimp only
      rw [← (rm_eq _ _ _).2]
      cases (extractRmRefs _ _ _).2 <;> rfl
  · refine ⟨c, ?_⟩
    unfold refsOf
    dsimp only
    exact (congrArg (fun x : Except String Refs => x >>= fun v => scanX64Func.go elf va s (off + len) (len :: z) c g v ds)
      (avx_body (va + off + len) _ r)).trans rfl
  · refine ⟨c, ?_⟩
    unfold refsOf
    split
    all_goals first | rfl | (exfalso; solve_by_elim)

end

end Wave0.Disc
