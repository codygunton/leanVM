module

public import ProverAsm.Witness.LibHost
public import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# Labels that are alone at their addresses, on a model host (x86-64)

`LabelsAlone ls` says that no other label of the program is at an address of `ls`. On a host whose directives stand one after the other (`seqHost`) it follows from the directives next to each label: the one before has a byte, and so has the one after (`AtLabel`).
`alone_of`: each label of `ls` is at such a place. `atLabel_code`, `atLabel_lib`: the place from a check of one function, or of the library's text. `LabelsAlone.mask`: it stays where code is data.
-/

namespace ProverAsm.Witness.SeqHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost

@[expose] public section

/-- The program is empty, or its last directive has a byte. -/
def Tight (p : Program) : Prop := p = [] ∨ ∃ q d, p = q ++ [d] ∧ 0 < unit d

/-- **The label `l` is between two directives that have bytes**, or it is the program's first directive. -/
def AtLabel (l : Label) (p : Program) : Prop := ∃ a d c, p = a ++ .label l :: d :: c ∧ 0 < unit d ∧ Tight a

/-- The check of one text: its last directive has a byte. -/
def lastOk (p : Program) : Bool := match p.getLast? with | some d => decide (0 < unit d) | none => false

/-- The text begins with the label `l` and a directive that has a byte. -/
def headOk (l : Label) (p : Program) : Bool := match p with | .label l' :: d :: _ => l' == l && decide (0 < unit d) | _ => false

/-- The text has the label `l` between two directives that have bytes. -/
def midOk (l : Label) (p : Program) : Bool :=
  let i := p.findIdx (·.isLabel l)
  decide (0 < i) && (match p[i - 1]? with | some d => decide (0 < unit d) | none => false) && (match p[i]? with | some (.label l') => l' == l | _ => false) && match p[i + 1]? with | some d => decide (0 < unit d) | none => false

end

public section

private theorem tight_last {p : Program} (h : lastOk p = true) : Tight p := by
  unfold lastOk at h
  split at h
  · next d e =>
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 e
    exact .inr ⟨q, d, rfl, of_decide_eq_true h⟩
  · cases h

private theorem last_ne {p : Program} (h : lastOk p = true) : p ≠ [] := by
  rintro rfl
  cases h

private theorem Tight.append {p q : Program} (hq : Tight q) (h : q ≠ []) : Tight (p ++ q) := by
  rcases hq with rfl | ⟨a, d, rfl, hd⟩
  · exact absurd rfl h
  · exact .inr ⟨p ++ a, d, by rw [List.append_assoc], hd⟩

private theorem tight_joined : ∀ {fs : List Fn}, (∀ f ∈ fs, lastOk f.code = true) → Tight (joined fs)
  | [], _ => .inl rfl
  | f :: fs, h => by
    rw [joined_cons]
    rcases tight_joined fun g hg ↦ h g (List.mem_cons_of_mem _ hg) with e | ⟨q, d, e, hd⟩
    · rw [e, List.append_nil]
      exact tight_last (h f List.mem_cons_self)
    · rw [e]
      exact Tight.append (.inr ⟨q, d, rfl, hd⟩) (by simp)

/-- Before the end of a program whose last directive has a byte there are fewer bytes. -/
private theorem tight_take {a : Program} (h : Tight a) {k : Nat} (hk : k < a.length) : bytes (a.take k) < bytes a := by
  rcases h with rfl | ⟨q, d, rfl, hd⟩
  · exact absurd hk (Nat.not_lt_zero _)
  · rw [List.length_append] at hk
    have hk : k ≤ q.length := Nat.le_of_lt_succ hk
    rw [List.take_append_of_le_length hk, bytes_append]
    have h1 := bytes_take q k
    have h2 : bytes [d] = unit d := by simp [bytes]
    omega

private theorem int_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : Int64.ofNat x = Int64.ofNat y) : x = y := by
  have h := congrArg Int64.toBitVec h
  rw [Int64.toBitVec_ofNat', Int64.toBitVec_ofNat'] at h
  have h := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- **Labels at such places are alone.** -/
theorem alone_of {p : Program} {hb : bytes p < 2 ^ 64} (hn : (progLabels p).Nodup) {ls : List Label} (h : ∀ l ∈ ls, AtLabel l p) : @LabelsAlone (seqHost p hb) ls := by
  refine @LabelsAlone.mk (seqHost p hb) _ (fun l hl k l' hk e ↦ ?_) fun l hl ↦ ?_
  · obtain ⟨a, d, c, rfl, hd, ht⟩ := h l hl
    have hk : (a ++ .label l :: d :: c)[k]? = some (.label l') := hk
    have hj : (a ++ .label l :: d :: c)[a.length]? = some (.label l) := by simp
    have e := int_inj (Nat.lt_of_le_of_lt (bytes_take _ _) hb) (Nat.lt_of_le_of_lt (bytes_take _ _) hb) ((seq_addr (hb := hb) k).symm.trans (e.trans (seq_label (hb := hb) hn hj)))
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at e
    rcases Nat.lt_trichotomy k a.length with g | g | g
    · rw [List.take_append_of_le_length (Nat.le_of_lt g)] at e
      exact absurd e (Nat.ne_of_lt (tight_take ht g))
    · rw [g, hj] at hk
      injection hk with hk
      injection hk with hk
      exact hk ▸ hl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt g
      rcases n with _ | n
      · have : (a ++ .label l :: d :: c)[a.length + 1]? = some d := by simp
        rw [show a.length + 0 + 1 = a.length + 1 by omega, this] at hk
        injection hk with hk
        rw [hk] at hd
        exact absurd hd (Nat.lt_irrefl 0)
      · rw [show a.length + (n + 1) + 1 = a.length + (n + 2) by omega, List.take_length_add_append, bytes_append] at e
        have h1 : bytes ((.label l :: d :: c : Program).take (n + 2)) = unit d + bytes (c.take n) := by simp [bytes, unit]
        omega
  · obtain ⟨a, d, c, rfl, -, -⟩ := h l hl
    have hj : (a ++ .label l :: d :: c)[a.length]? = some (.label l) := by simp
    exact .inl ⟨a.length, hj, (seq_addr (hb := hb) _).trans (seq_label (hb := hb) hn hj).symm⟩

/-- **The first label of a function of `gs`** is at such a place, where the last directive of each function of `gs` has a byte. `hs`: the functions after them. -/
theorem atLabel_code {gs hs : List Fn} {L : List Label} {lib : Program} {l : Label} (ht : ∀ f ∈ gs, lastOk f.code = true) {f : Fn} (hf : f ∈ gs) (h : headOk l f.code = true) : AtLabel l (placeProg (gs ++ hs) L ++ lib) := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hf
  rw [show as ++ f :: bs ++ hs = as ++ f :: (bs ++ hs) by simp]
  generalize bs ++ hs = bs at ht ⊢
  unfold headOk at h
  split at h
  · next l' d c e =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := beq_iff_eq.1 h1
    refine ⟨joined as, d, c ++ joined bs ++ (.nops (dataAt - bytes (joined (as ++ f :: bs))) :: windows [] L) ++ lib, ?_, of_decide_eq_true h2, tight_joined fun g hg ↦ ht g (List.mem_append_left _ hg)⟩
    unfold placeProg
    generalize (Kraken.Directive.nops (dataAt - bytes (joined (as ++ f :: bs))) :: windows [] L : Program) = w
    rw [joined_append, joined_cons, e]
    simp
  · cases h

/-- **A label of the library's text** is at such a place. -/
theorem atLabel_lib {p lib : Program} {l : Label} (h : midOk l lib = true) : AtLabel l (p ++ lib) := by
  unfold midOk at h
  generalize lib.findIdx (·.isLabel l) = i at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ : (((decide (0 < i) = true ∧ _) ∧ _) ∧ _) := by simpa only [Bool.and_eq_true] using h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (of_decide_eq_true h1))
  rw [Nat.succ_sub_one] at h2
  split at h2
  case h_2 => cases h2
  next x hx =>
  split at h3
  case h_2 => cases h3
  next l' hl =>
  obtain rfl := beq_iff_eq.1 h3
  split at h4
  case h_2 => cases h4
  next d hd =>
  obtain ⟨b1, e1⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨b2, e2⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨b3, e3⟩ := List.getElem?_eq_some_iff.1 hd
  refine ⟨p ++ lib.take (i + 1), d, lib.drop (i + 3), ?_, of_decide_eq_true h4, .inr ⟨p ++ lib.take i, x, ?_, of_decide_eq_true h2⟩⟩
  · rw [List.append_assoc]
    congr 1
    conv => lhs; rw [← List.take_append_drop (i + 1) lib, List.drop_eq_getElem_cons b2, List.drop_eq_getElem_cons b3, e2, e3]
  · rw [List.append_assoc, List.take_succ_eq_append_getElem b1, e1]

/-- **They stay alone where code is data.** -/
theorem _root_.NativeRustcX64.LabelsAlone.mask [H : Host] {ls : List Label} {M : Nat → Prop} [DecidablePred M] (h : LabelsAlone ls) : @LabelsAlone (H.mask M) ls := by
  refine @LabelsAlone.mk (H.mask M) _ (fun l hl k l' hk e ↦ ?_) fun l hl ↦ ?_
  · rw [show (H.mask M).prog[k]? = _ from maskProg_getElem? k] at hk
    obtain ⟨d, hd, e'⟩ := Option.map_eq_some_iff.1 hk
    rw [mask_inst, mask_addrOf] at e
    unfold maskAt at e'
    split at e'
    · cases e'
    · exact h.alone l hl k l' (hd.trans (congrArg some e')) e
  · rcases h.here l hl with ⟨j, hj, e⟩ | h
    · refine .inl ⟨j, ?_, by rw [mask_inst, mask_addrOf]; exact e⟩
      rw [show (H.mask M).prog[j]? = _ from maskProg_getElem? j, hj, Option.map_some]
      unfold maskAt
      rw [ite_eq_right]
      rintro ⟨-, hz⟩
      unfold Kraken.Layout.size at hz
      rw [hj] at hz
      exact absurd hz (Nat.lt_irrefl 0)
    · refine .inr fun k hk ↦ ?_
      rw [mask_inst, mask_addrOf] at hk
      exact (mask_size k).trans (h k hk)

end

end ProverAsm.Witness.SeqHost

#guard_axioms ProverAsm.Witness.SeqHost.alone_of
#guard_axioms NativeRustcX64.LabelsAlone.mask
