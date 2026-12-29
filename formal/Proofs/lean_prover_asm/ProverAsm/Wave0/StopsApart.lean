module

public import Bridge.ProverAsm.StatementX64.BinaryX64
public import Elf.X64.ExtLayout
public import Elf.X64.Linear
import all Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.ElfWitness

/-!
# `StopsApart` from a check of the sections

`stopsCheck` looks at the sections' addresses and first labels only, not at each directive. `stopsApart_of_check`: it
gives `StopsApart`. The reason is `same_addr`: if a directive of section `t` has the address at which section `m` starts,
then `t` starts there too, or `t` ends there and its last directive is no instruction.
-/

namespace Wave0.Instance

open NativeRustc NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

@[expose] public section

/-- The label at a section's start. -/
def headOf (s : FlatSec Instr ConstExpr) : Option Label :=
  match s.prog with
  | .label l :: _ => some l
  | _ => none

/-- The address of the first section that starts with `l`. -/
def headAddr (secs : List (FlatSec Instr ConstExpr)) (l : Label) : Option Nat :=
  (secs.find? fun s => headOf s == some l).map (·.vaddr)

def endsInInstr (p : Program) : Bool :=
  match p.getLast? with
  | some (.instr _) => true
  | _ => false

def onlyStop (p : Program) : Bool :=
  match p with
  | [.label l] => proverStops.contains l
  | _ => false

/-- Section `t` holds no directive but a stop entry's label at the address of the stop section `s`. -/
def apartFrom (s t : FlatSec Instr ConstExpr) : Bool :=
  headOf t == headOf s || onlyStop t.prog ||
    (t.vaddr != s.vaddr && (t.vaddr + t.byteLen != s.vaddr || endsInInstr t.prog))

def stopsCheck (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  proverStops.all (fun l => (headAddr secs l).isSome) && proverCallables.all (fun l => (headAddr secs l).isSome) &&
    secs.all fun s => match headOf s with
      | some l => !proverStops.contains l || secs.all (apartFrom s)
      | none => true

theorem headOf_eq {s : FlatSec Instr ConstExpr} {l : Label} (h : headOf s = some l) :
    ∃ rest, s.prog = .label l :: rest := by
  unfold headOf at h
  split at h
  · next x rest e => exact ⟨rest, by rw [e, Option.some.inj h]⟩
  · cases h

theorem sec_of_headAddr {secs : List (FlatSec Instr ConstExpr)} {l : Label} {v : Nat} (h : headAddr secs l = some v) :
    ∃ s ∈ secs, headOf s = some l ∧ s.vaddr = v := by
  obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs, e⟩

/-! ## Offsets of sections in the flattened program -/

theorem flatOffset_succ : ∀ (secs : List (FlatSec Instr ConstExpr)) (m : Nat) (hm : m + 1 < secs.length),
    flatOffsetOf secs (m + 1) = flatOffsetOf secs m + (secs[m]'(by omega)).prog.length + 1
  | [], _, hm => by simp at hm
  | [_], _, hm => by simp at hm
  | s :: s' :: rest, 0, _ => by simp [flatOffsetOf]
  | s :: s' :: rest, m + 1, hm => by
    have ih := flatOffset_succ (s' :: rest) m (by simpa using hm)
    simp only [flatOffsetOf, List.getElem_cons_succ] at ih ⊢
    omega

theorem flatOffset_lt {secs : List (FlatSec Instr ConstExpr)} {m m' : Nat} (h : m < m') (hm' : m' < secs.length) :
    flatOffsetOf secs m + (secs[m]'(by omega)).prog.length + 1 ≤ flatOffsetOf secs m' := by
  induction m' with
  | zero => omega
  | succ n ih =>
    have e := flatOffset_succ secs n hm'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · have := ih h (by omega)
      omega
    · omega

/-- The filler behind section `m`. -/
theorem flat_gap : ∀ (secs : List (FlatSec Instr ConstExpr)) (m : Nat) (hm : m + 1 < secs.length),
    (flattenProg (.int64 0) secs)[flatOffsetOf secs m + (secs[m]'(by omega)).prog.length]? =
      some (.word (secs[m + 1].vaddr - ((secs[m]'(by omega)).vaddr + (secs[m]'(by omega)).byteLen)) (.int64 0))
  | [], _, hm => by simp at hm
  | [_], _, hm => by simp at hm
  | s :: s' :: rest, 0, _ => by simp [flattenProg, flatOffsetOf]
  | s :: s' :: rest, m + 1, hm => by
    have ih := flat_gap (s' :: rest) m (by simpa using hm)
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_succ, List.append_assoc] at ih ⊢
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega), ← ih]
    congr 1
    simp only [List.length_singleton]
    omega

/-! ## Directives at one address -/

/-- Between two directives at one address, every directive has size `0`. -/
theorem size_zero [Host] {a b i : Nat} {d : Directive} (h : Host.addrOf a = Host.addrOf b) (ha : a ≤ i) (hb : i < b)
    (hd : Host.prog[i]? = some d) : Host.layout.size i = 0 := by
  have hs := Host.sizeBefore_eq_of_addrOf_eq h
  have h1 := Host.exe.sizeBefore_mono ha
  have h2 := Host.exe.sizeBefore_mono (show i + 1 ≤ b from hb)
  have h3 := Host.exe.sizeBefore_add i 1
  have hc : Host.exe.program[i]? = some {directive := d, size := Host.layout.size i} := by
    rw [Host.exe_getElem?, hd]
    rfl
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hc
  rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero, he] at h3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h3
  omega

theorem addr_between [Host] {a b i : Nat} (h : Host.addrOf a = Host.addrOf b) (ha : a ≤ i) (hb : i ≤ b) :
    Host.addrOf i = Host.addrOf b := by
  have hs := Host.sizeBefore_eq_of_addrOf_eq h
  have h1 := Host.exe.sizeBefore_mono ha
  have h2 := Host.exe.sizeBefore_mono hb
  have e : Host.exe.sizeBefore i = Host.exe.sizeBefore b := by omega
  unfold Host.addrOf Kraken.Executable.addrOf
  rw [e]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have h := congrArg (fun v : Int64 => v.toBitVec.toNat) h
  have e (n : Nat) : (Int64.ofNat n).toBitVec.toNat = n % 2 ^ 64 := rfl
  simpa only [e, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- Section `m` of the sorted sections: its place, its address, and its bounds against the later ones. -/
theorem sortedSec (hX : lay.structuralOkExt spec X = true) {m : Nat} (hm : m < (lay.sortedSectionsExt spec X).length) :
    letI : Host := mkX64HostExt spec lay X hX
    Placed (lay.sortedSectionsExt spec X)[m].prog (flatOffsetOf (lay.sortedSectionsExt spec X) m) ∧
      Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) m) =
        Int64.ofNat (lay.sortedSectionsExt spec X)[m].vaddr ∧
      (lay.sortedSectionsExt spec X)[m].vaddr + (lay.sortedSectionsExt spec X)[m].byteLen < 2 ^ 64 ∧
      ∀ m' (hm' : m' < (lay.sortedSectionsExt spec X).length), m < m' →
        (lay.sortedSectionsExt spec X)[m].vaddr + (lay.sortedSectionsExt spec X)[m].byteLen ≤
          (lay.sortedSectionsExt spec X)[m'].vaddr := by
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at h
  have hnodup : (progLabels (lay.flatProgExt spec X)).Nodup := nodup_of_labelKeys (allDistinct_sound h.2)
  obtain ⟨-, h2, h3⟩ := flatSecsOk_chain _ _ 0 h.1.2 m hm
  let _ : Host := mkX64HostExt spec lay X hX
  have hinf : (lay.sortedSectionsExt spec X)[m].prog.IsInfixAt Host.prog
      (flatOffsetOf (lay.sortedSectionsExt spec X) m) := by
    have h := flat_isInfixAt (ConstExpr.int64 0) (lay.sortedSectionsExt spec X) m hm
    exact h
  refine ⟨⟨hinf, fun j hj => ?_⟩, ?_, h2, h3⟩
  · cases hd : (lay.sortedSectionsExt spec X)[m].prog[j] with
    | label l =>
      obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hj
      exact findIdx?_label_of_nodup Host.prog hnodup hkj (hget.trans hd)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  · have h := flatSecsOk_addrOf (lay.flatLayoutExt spec X) (.int64 0) (lay.sortedSectionsExt spec X) rfl h.1.2 hm
    rw [← Sizes.toLayout_apply] at h
    exact h

/-- **The sections with a directive at the address of section `m`'s start.** -/
theorem same_addr (hX : lay.structuralOkExt spec X = true) {m t : Nat}
    (hm : m < (lay.sortedSectionsExt spec X).length) (ht : t < (lay.sortedSectionsExt spec X).length) (hne : t ≠ m)
    {k : Nat} (h1 : flatOffsetOf (lay.sortedSectionsExt spec X) t ≤ k)
    (h2 : k < flatOffsetOf (lay.sortedSectionsExt spec X) t + (lay.sortedSectionsExt spec X)[t].prog.length) :
    letI : Host := mkX64HostExt spec lay X hX
    Host.addrOf k = Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) m) →
      (lay.sortedSectionsExt spec X)[t].vaddr = (lay.sortedSectionsExt spec X)[m].vaddr ∨
      ((lay.sortedSectionsExt spec X)[t].vaddr + (lay.sortedSectionsExt spec X)[t].byteLen =
        (lay.sortedSectionsExt spec X)[m].vaddr ∧ endsInInstr (lay.sortedSectionsExt spec X)[t].prog = false) := by
  let _ : Host := mkX64HostExt spec lay X hX
  intro ha
  obtain ⟨-, am, bm, -⟩ := sortedSec hX hm
  obtain ⟨pt, at', bt, ct⟩ := sortedSec hX ht
  have hsize : ∀ {i : Nat} {d : Directive}, Host.prog[i]? = some d →
      Host.layout.size i = (lay.flatLayoutExt spec X).size d i := fun h => Sizes.toLayout_size _ _ h
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · right
    have hle := flatOffset_lt h hm
    have ht1 : t + 1 < (lay.sortedSectionsExt spec X).length := by omega
    have hgap : Host.prog[flatOffsetOf (lay.sortedSectionsExt spec X) t +
        (lay.sortedSectionsExt spec X)[t].prog.length]? = _ := flat_gap (lay.sortedSectionsExt spec X) t ht1
    have hz := size_zero ha (i := flatOffsetOf (lay.sortedSectionsExt spec X) t +
      (lay.sortedSectionsExt spec X)[t].prog.length) (by omega) (by omega) hgap
    rw [hsize hgap] at hz
    have hz : (lay.sortedSectionsExt spec X)[t + 1].vaddr -
      ((lay.sortedSectionsExt spec X)[t].vaddr + (lay.sortedSectionsExt spec X)[t].byteLen) = 0 := hz
    have hc := ct (t + 1) ht1 (by omega)
    obtain ⟨-, a1, b1, -⟩ := sortedSec hX ht1
    have e1 := flatOffset_succ (lay.sortedSectionsExt spec X) t ht1
    have hb := addr_between ha (i := flatOffsetOf (lay.sortedSectionsExt spec X) (t + 1)) (by omega) (by omega)
    rw [a1, am] at hb
    have hv := ofNat_inj (by omega) (by omega) hb
    refine ⟨by omega, ?_⟩
    cases hl : endsInInstr (lay.sortedSectionsExt spec X)[t].prog with
    | false => rfl
    | true =>
      exfalso
      unfold endsInInstr at hl
      split at hl
      · next x hx =>
        rw [List.getLast?_eq_getElem?] at hx
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨hkj, hget⟩ := isInfixAt_getElem pt.1 hlt
        have hp : Host.prog[flatOffsetOf (lay.sortedSectionsExt spec X) t +
            ((lay.sortedSectionsExt spec X)[t].prog.length - 1)]? = some (.instr x) :=
          List.getElem?_eq_some_iff.mpr ⟨hkj, hget.trans he⟩
        have h0 := size_zero ha (by omega) (by omega) hp
        rw [hsize hp] at h0
        have hpos := (lay.flatLayoutExt spec X).instrSize_pos (flatOffsetOf (lay.sortedSectionsExt spec X) t +
            ((lay.sortedSectionsExt spec X)[t].prog.length - 1))
        have h0 : (lay.flatLayoutExt spec X).instrSize (flatOffsetOf (lay.sortedSectionsExt spec X) t +
            ((lay.sortedSectionsExt spec X)[t].prog.length - 1)) = 0 := h0
        omega
      · cases hl
  · left
    have hle := flatOffset_lt h ht
    have hb := addr_between ha.symm (i := flatOffsetOf (lay.sortedSectionsExt spec X) t) (by omega) h1
    rw [ha, at', am] at hb
    exact ofNat_inj (by omega) (by omega) hb

/-- A label that starts section `m` is only there. -/
theorem index_of_head (hX : lay.structuralOkExt spec X = true) {m : Nat}
    (hm : m < (lay.sortedSectionsExt spec X).length) {l : Label}
    (hl : headOf (lay.sortedSectionsExt spec X)[m] = some l) :
    letI : Host := mkX64HostExt spec lay X hX
    0 < (lay.sortedSectionsExt spec X)[m].prog.length ∧
      Host.prog[flatOffsetOf (lay.sortedSectionsExt spec X) m]? = some (.label l) ∧
      ∀ j, Host.prog[j]? = some (.label l) → j = flatOffsetOf (lay.sortedSectionsExt spec X) m := by
  let _ : Host := mkX64HostExt spec lay X hX
  obtain ⟨pm, -⟩ := sortedSec hX hm
  obtain ⟨rest, e⟩ := headOf_eq hl
  have hpos : 0 < (lay.sortedSectionsExt spec X)[m].prog.length := by rw [e]; simp
  have h0 : (lay.sortedSectionsExt spec X)[m].prog[0] = .label l := by simp [e]
  have hf := pm.2 0 hpos
  rw [h0] at hf
  have hf : Host.prog.findIdx? (· = .label l) = some (flatOffsetOf (lay.sortedSectionsExt spec X) m + 0) := hf
  obtain ⟨hkj, hget⟩ := isInfixAt_getElem pm.1 hpos
  refine ⟨hpos, List.getElem?_eq_some_iff.mpr ⟨hkj, hget.trans h0⟩, fun j hj => ?_⟩
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at h
  have hnodup : (progLabels (lay.flatProgExt spec X)).Nodup := nodup_of_labelKeys (allDistinct_sound h.2)
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hj
  have hj' : Host.prog.findIdx? (· = .label l) = some j := findIdx?_label_of_nodup Host.prog hnodup hlt he
  exact Option.some.inj (hj'.symm.trans hf)

/-- **`StopsApart` from the check of the sections.** -/
theorem stopsApart_of_check (hX : lay.structuralOkExt proverX64ElfSpec X = true)
    (hc : stopsCheck (lay.rawSectionsExt proverX64ElfSpec X) = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    StopsApart (lay.sortedSectionsExt proverX64ElfSpec X) := by
  let _ : Host := mkX64HostExt proverX64ElfSpec lay X hX
  simp only [stopsCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨hs, hcl⟩, hap⟩ := hc
  -- a label that starts a section, by its index in the sorted sections
  have hidx : ∀ l, (headAddr (lay.rawSectionsExt proverX64ElfSpec X) l).isSome = true →
      ∃ m, ∃ hm : m < (lay.sortedSectionsExt proverX64ElfSpec X).length,
        headOf (lay.sortedSectionsExt proverX64ElfSpec X)[m] = some l := fun l h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨s, hs, hh, -⟩ := sec_of_headAddr hv
    obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp ((mem_sortByVaddr _ _).mpr hs)
    exact ⟨m, hm, (congrArg headOf e).trans hh⟩
  -- the check at two indices
  have hpair : ∀ m (hm : m < (lay.sortedSectionsExt proverX64ElfSpec X).length) s,
      headOf (lay.sortedSectionsExt proverX64ElfSpec X)[m] = some s → s ∈ proverStops →
      ∀ t (ht : t < (lay.sortedSectionsExt proverX64ElfSpec X).length), t ≠ m → ∀ k,
        flatOffsetOf (lay.sortedSectionsExt proverX64ElfSpec X) t ≤ k →
        k < flatOffsetOf (lay.sortedSectionsExt proverX64ElfSpec X) t +
          (lay.sortedSectionsExt proverX64ElfSpec X)[t].prog.length →
        Host.addrOf k = Host.addrOf (flatOffsetOf (lay.sortedSectionsExt proverX64ElfSpec X) m) →
        onlyStop (lay.sortedSectionsExt proverX64ElfSpec X)[t].prog = true := by
    intro m hm s hh hst t ht hne k h1 h2 ha
    have hm' := (mem_sortByVaddr _ _).mp (List.getElem_mem hm)
    have ht' := (mem_sortByVaddr _ _).mp (List.getElem_mem ht)
    have h := List.all_eq_true.mp hap _ hm'
    rw [hh] at h
    simp only [List.contains_eq_mem, hst, decide_true, Bool.not_true, Bool.false_or] at h
    have h := List.all_eq_true.mp h _ ht'
    simp only [apartFrom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with (h | h) | ⟨h, h'⟩
    · exfalso
      have e1 := (index_of_head hX ht (h.trans hh)).2.1
      have e2 := (index_of_head hX hm hh).2.2 _ e1
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := flatOffset_lt h hm
        omega
      · have := flatOffset_lt h ht
        omega
    · exact h
    · exfalso
      rcases same_addr hX hm ht hne h1 h2 ha with e | ⟨e, e'⟩
      · exact h e
      · rcases h' with h' | h'
        · exact h' e
        · rw [e'] at h'
          cases h'
  refine ⟨fun l hl hns s hs' heq => ?_, fun s hs' j hj k ha hnl t hin => ?_⟩
  · obtain ⟨m, hm, hh⟩ := hidx s (List.all_eq_true.mp hs s hs')
    obtain ⟨t, ht, hh'⟩ := hidx l (List.all_eq_true.mp hcl l hl)
    obtain ⟨hpos, -⟩ := index_of_head hX ht hh'
    have hne : t ≠ m := by
      rintro rfl
      exact hns (Option.some.inj (hh'.symm.trans hh) ▸ hs')
    have hlab : ∀ {n : Nat} (hn : n < (lay.sortedSectionsExt proverX64ElfSpec X).length) {x : Label},
        headOf (lay.sortedSectionsExt proverX64ElfSpec X)[n] = some x →
        Kraken.label! x = Host.addrOf (flatOffsetOf (lay.sortedSectionsExt proverX64ElfSpec X) n) := fun {n} hn {x} hx => by
      obtain ⟨rest, e⟩ := headOf_eq hx
      have h := (sortedSec hX hn).1.label (j := 0) (l := x) (by rw [e]; rfl)
      rwa [Nat.add_zero] at h
    have h := hpair m hm s hh hs' t ht hne _ (Nat.le_refl _) (by omega) ((hlab ht hh').symm.trans (heq.trans (hlab hm hh)))
    obtain ⟨rest, e⟩ := headOf_eq hh'
    rw [e] at h
    unfold onlyStop at h
    split at h
    · next x ex =>
      have ex := Kraken.Directive.label.inj (List.cons.inj ex).1
      rw [← ex] at h
      exact hns (by simpa using h)
    · cases h
  · obtain ⟨m, hm, hh⟩ := hidx s (List.all_eq_true.mp hs s hs')
    obtain ⟨hpos, -, huniq⟩ := index_of_head hX hm hh
    have ej := huniq j hj
    obtain ⟨sec, hsec, h1, h2⟩ := hin
    obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.mp hsec
    by_cases hne : t = m
    · subst hne
      exact ⟨_, hsec, by omega, by omega⟩
    · exfalso
      rw [ej] at ha
      have h := hpair m hm s hh hs' t ht hne k h1 h2 ha
      unfold onlyStop at h
      split at h
      · next x ex =>
        have hk : headOf (lay.sortedSectionsExt proverX64ElfSpec X)[t] = some x := by rw [headOf, ex]
        have e := (index_of_head hX ht hk).2.1
        rw [ex] at h2
        have : k = flatOffsetOf (lay.sortedSectionsExt proverX64ElfSpec X) t := by
          simp only [List.length_singleton] at h2
          omega
        rw [← this] at e
        exact hnl x e (by simpa using h)
      · cases h

end

end Wave0.Instance
