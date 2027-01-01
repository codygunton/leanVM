module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepFC
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepFC

/-!
# A level of the climb: a full parent's split, the three copies

From `FB pi` (the new node `N` a region) to `F3 pi`: `N`'s `parent` and length, the keys', values'
and edges' `memcpy` from the parent `P` past the middle `m = smid pi`, `P`'s length `m`, the
middle entry read (ghosts `97` to `100`). The maps of `P` and `N` (`fP3`, `fN3`) are the split's
(`okS`, decided for `m` of `4` to `6`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- `N`'s `parent` and length, stored before the keys' copy. -/
def wsFB (m : Nat) : List (Nat × Sym × Nat) := [(0, .lit 0, 8), (362, .lit (10 - m), 2)]

/-- `P`'s length, stored before the edges' copy. -/
def wsF2 (m : Nat) : List (Nat × Sym × Nat) := [(362, .lit m, 2)]

def fP1 (m : Nat) : Nat → Option Src := fPw true idF (wsFB m)
def fN1 (m : Nat) : Nat → Option Src :=
  cpF (fNw true noF (wsFB m)) (fP1 m) 8 (8 + 8 * (m + 1)) (8 * (10 - m))
def fP2 (m : Nat) : Nat → Option Src := fPw true (fP1 m) []
def fN2 (m : Nat) : Nat → Option Src :=
  cpF (fNw true (fN1 m) []) (fP2 m) 96 (96 + 24 * (m + 1)) (24 * (10 - m))
def fP3 (m : Nat) : Nat → Option Src := fPw false (fP2 m) (wsF2 m)
def fN3 (m : Nat) : Nat → Option Src :=
  cpF (fNw false (fN2 m) (wsF2 m)) (fP3 m) 368 (368 + 8 * (m + 1)) (8 * (11 - m))

/-- **The split's maps**: `N`'s holds `splitRF`'s claims, its `parent` `0` and its length `10 - m`;
`P`'s is the identity but its length `m`. -/
def okS (m : Nat) : Bool :=
  (List.range 464).all fun t ↦
    (match splitRF m t with
      | some s => fN3 m t == some s
      | none => true) &&
    (!decide (t < 8) || fN3 m t == some (.lt 0 t)) &&
    (!decide (362 ≤ t ∧ t < 364) || fN3 m t == some (.lt (10 - m) (t - 362))) &&
    fP3 m t == if 362 ≤ t ∧ t < 364 then some (.lt m (t - 362)) else some (.old t)

theorem okS_all : ∀ m < 7, 4 ≤ m → okS m = true := by decide +kernel

theorem okS_spec {m : Nat} (h : okS m = true) {t : Nat} (ht : t < 464) :
    (∀ s, splitRF m t = some s → fN3 m t = some s) ∧ (t < 8 → fN3 m t = some (.lt 0 t)) ∧
      (362 ≤ t ∧ t < 364 → fN3 m t = some (.lt (10 - m) (t - 362))) ∧
      fP3 m t = if 362 ≤ t ∧ t < 364 then some (.lt m (t - 362)) else some (.old t) := by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨fun s hs => ?_, fun h => h2.resolve_left (not_not.mpr h), fun h => h3.resolve_left
    (not_not.mpr h), h4⟩
  rw [hs] at h1
  simpa using h1

/-- `splitRF` on the edges: the split node's edge past the middle. -/
theorem splitRF_edge {m t : Nat} (h1 : 368 ≤ t) (h2 : t < 368 + 8 * (11 - m)) :
    splitRF m t = some (.old (t + 8 * (m + 1))) := by
  unfold splitRF
  split_ifs <;> first | rfl | omega

theorem smid_range (pi : Nat) : smid pi < 7 ∧ 4 ≤ smid pi := by
  unfold smid; split_ifs <;> omega

/-- A sub-map: fewer claims. -/
theorem XMap.sub {g : Nat → BitVec 64} {d0 d : DataMem} {a b : BitVec 64} {f f' : Nat → Option Src}
    (h : XMap g d0 d a b f) (hs : ∀ t < 464, ∀ s, f' t = some s → f t = some s) :
    XMap g d0 d a b f' := fun t ht s h' => h t ht s (hs t ht s h')

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The middle entry read** at `FB`: `P`'s entry `m`, from its bytes (the identity map). -/
theorem mid_read {pi : Nat} {g : Nat → BitVec 64} {st : MachineState} (P : FNode) (d0 : DataMem)
    (hPa : P.a = g 89) (hat : P.At d0) (hPL : P.vals.length = 11)
    (hmap : XMap g d0 st.data.dmem P.a P.a idF) (_ : MidG none P g) :
    MidG (some (smid pi)) P (gOf (σM (smid pi)) ((FB pi).envAt r.k g st.data)) := by
  intro m hm
  cases hm
  have hm11 : smid pi < 11 := by have := smid_range pi; omega
  have hv := hat.2.2.2.2.1 (smid pi) (by omega)
  let env := (FB pi).envAt r.k g st.data
  have hb : env.regions[11]? = some (P.a, 464) := by rw [hPa]; rfl
  have hld : ∀ {o v : Nat}, o + 8 ≤ 464 → UsizeAt d0 (off P.a o) v → (env.load 11 o 8).toNat = v := by
    intro o v ho hu
    have hu' := usize_xmap hmap (o1 := o) ho (fun t _ => rfl) hu
    rw [load_usize hb hu', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  refine ⟨P.vals[smid pi], List.getElem?_eq_getElem (by omega), ?_, ?_, ?_, ?_⟩
  · exact hld (by omega) hv.2.1
  · exact hld (by omega) hv.2.2.1
  · exact hld (by omega) hv.2.2.2.1
  · exact hld (by omega) hv.1

/-- **The three copies** (`FB` to `F3`). -/
theorem fb_f3 (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hcp : MemcpySpec rt Sc) {cj w pi : Nat} (hok : okF pi = true) {c91 c92 c95 : BitVec 64}
    {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (FB pi) (fun g' d ↦ g' 96 ≠ 0 ∧
      QF rt r cj w c91 c92 c95 (g' 96) idF noF none E g' d) g st) :
    Eventually (step1 Host.exe) (r.In S (F3 pi) (QF rt r cj w c91 c92 c95 (g 96) (fP3 (smid pi))
      (fN3 (smid pi)) (some (smid pi)) E)) st := by
  simp only [okF, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hFB⟩, hF1⟩, hF2⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have h96 := hA.p.1
  have hA' := at_facts (Q := QF rt r cj w c91 c92 c95 (g 96) idF noF none E) hA hA.p.2
  have hm := smid_range pi
  obtain ⟨l1, hw1, hP1⟩ := m1_spec hFB
  simp only [Bool.and_eq_true] at hP1
  obtain ⟨l2, hw2, hP2⟩ := m1_spec hF1
  simp only [Bool.and_eq_true] at hP2
  obtain ⟨l3, hw3, hP3⟩ := m1_spec hF2
  simp only [Bool.and_eq_true] at hP3
  have hv0 : ∀ q ∈ ([] : List (Nat × Sym × Nat)), ∀ j, q.2.1 = .var j → j < 96 := fun _ h => by cases h
  have hw0 : ∀ q ∈ ([] : List (Nat × Sym × Nat)), q.1 + q.2.2 ≤ 464 := fun _ h => by cases h
  refine Eventually.bind (qf_call hr hS hSc hcp rfl rfl hA' h96 hw1 (.inl rfl)
    (σ := σM (smid pi)) (fun q hq => by
      simp only [σM, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp)
    (fun P d0 hPa hat hPL hmap hM => mid_read P d0 hPa hat hPL hmap hM) true hP1.1
    (fun q hq j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp at hj)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp)
    (by omega) (by omega) (by omega)) fun st1 ⟨g1, hA1⟩ => ?_
  refine Eventually.bind (qf_call hr hS hSc hcp rfl rfl hA1 h96 hw2 (.inl rfl) (σ := [])
    (fun _ h => by cases h) (fun _ _ _ _ _ _ h => h) true hP2.1 hv0 hw0
    (by omega) (by omega) (by omega)) fun st2 ⟨g2, hA2⟩ => ?_
  refine Eventually.bind (qf_call hr hS hSc hcp rfl rfl hA2 h96 hw3 (.inl rfl) (σ := [])
    (fun _ h => by cases h) (fun _ _ _ _ _ _ h => h) false hP3.1
    (fun q hq j hj => by simp only [List.mem_singleton] at hq; subst hq; simp at hj)
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp only; omega)
    (by omega) (by omega) (by omega)) fun st3 ⟨g3, hA3⟩ => .done _ ⟨g3, hA3⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
