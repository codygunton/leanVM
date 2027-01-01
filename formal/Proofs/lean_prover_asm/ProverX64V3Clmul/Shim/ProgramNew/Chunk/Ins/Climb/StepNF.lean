module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepLib
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkI

/-!
# A level of the climb: a non-full parent

From `Clk pi n` (`n < 11`): the parent `P` (region `12` at `Clk`, `11` after) takes the middle entry
at `pi` and the right half `R` at edge `pi + 1`.

- `pk_qi`: `PK` gives `QI` with the identity map.
- `nf_kl`: the `memmove`s of `P`'s keys, values and edges (`pi < n`) and the entry's `Vec`, to `KL`
  with `P`'s map `insF pi n`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-- The non-full insert's extra facts: a node at the left node's address (region `11` of `Clk`);
the middle entry's `Vec` and the right half the level's (`c91`, `c92`, `c95`). -/
def ENF (c91 c92 c95 : BitVec 64) (ns : List FNode) (_ : FNode) (g : Nat → BitVec 64) : Prop :=
  (∃ y ∈ ns, y.a = g 88) ∧ g 91 = c91 ∧ g 92 = c92 ∧ g 95 = c95

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- **`QI` at the climb knowing the parent**, with the identity map. -/
theorem pk_qi {cj w h H pi n : Nat} {g : Nat → BitVec 64} {d : MachineData} (hn : n < 11)
    (hp : PK rt r cj w h H pi n g d) :
    QI rt r cj w (vecBlock 2 (g 91).toNat (g 92).toNat) 0 (· = g 95) 89 n pi idF
      (ENF (g 91) (g 92) (g 95)) g d := by
  obtain ⟨ns, nL, nR, nT, v, P, hcx, hL, hLa, hLh, -, -, -, hRh, hP, hPa, hPn, -, hPh, hPe, -, -⟩ :=
    hp
  have hel := ((hcx.at0 P hP).2.2.2.2.2.2 (by omega)).1
  have hpi := (List.getElem?_eq_some_iff.mp hPe).1
  exact ⟨ns, nR, nT, v, d.dmem, P, hcx, hP, hPa, hPn, by omega, hn, by omega, by omega,
    fun _ _ _ _ _ _ _ => rfl, XMap.refl g P.a, ⟨nL, hL, hLa.trans (gQ_lt (by decide)).symm⟩,
    gQ_lt (by decide), gQ_lt (by decide), gQ_lt (by decide)⟩

/-- The regions of a cut with the parent `P` (`89`) and the right half (`95`): nodes. -/
theorem reg_pR {c : Cut2} (h : c.rs = baseRs ++ pR) {cj w : Nat} {ex : List HeapBlock} {k : Nat}
    {D : BitVec 64 → Prop} {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {d : MachineData} :
    ∀ ns nR nT v d0 X, Ctx rt r cj w ex k D ns nR nT v d0 g d → X ∈ ns → X.a = g 89 → 0 < X.h →
      E ns X (gQ g) → ∀ q b m, 11 ≤ q → (c.regions g)[q]? = some (b, m) →
        ∃ y ∈ ns, y.a = b ∧ m ≤ y.size :=
  fun _ nR _ _ _ X hc hX hXa hXh _ => reg_nodes h fun x hx => by
    simp only [pR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨X, hX, hXa, by rw [size_int hXh]⟩
    · exact ⟨nR, hc.hR, hc.hRa, nR.size_ge⟩

/-- The regions of `Clk`: the left node, the parent, the right half. -/
theorem reg_clk {pi n : Nat} {c91 c92 c95 : BitVec 64} {cj w : Nat} {ex : List HeapBlock} {k : Nat}
    {D : BitVec 64 → Prop} {g : Nat → BitVec 64} {d : MachineData} :
    ∀ ns nR nT v d0 X, Ctx rt r cj w ex k D ns nR nT v d0 g d → X ∈ ns → X.a = g 89 → 0 < X.h →
      ENF c91 c92 c95 ns X (gQ g) → ∀ q b m, 11 ≤ q → ((Clk pi n).regions g)[q]? = some (b, m) →
        ∃ y ∈ ns, y.a = b ∧ m ≤ y.size :=
  fun _ nR _ _ _ X hc hX hXa hXh hE => reg_nodes (l := [(88, 368), (89, 464), (95, 368)]) rfl
    fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · obtain ⟨⟨y, hy, hya⟩, -⟩ := hE
        exact ⟨y, hy, hya.trans (gQ_lt (by decide)), y.size_ge⟩
      · exact ⟨X, hX, hXa, by rw [size_int hXh]⟩
      · exact ⟨nR, hc.hR, hc.hRa, nR.size_ge⟩

end

theorem kl_rs (pi n : Nat) : (KL pi n).rs = baseRs ++ (pR ++ chRs (n - pi)) := rfl

theorem kl_len (pi n : Nat) : (KL pi n).rs.length = 13 + (n - pi) := by
  simp [kl_rs, baseRs, pR, chRs]; omega

theorem kl_ch {pi n j : Nat} (hj : j < n - pi) : (KL pi n).rs[13 + j]? = some (101 + j, 368) := by
  rw [kl_rs, ← List.append_assoc, List.getElem?_append_right (by simp [baseRs, pR]),
    show 13 + j - (baseRs ++ pR).length = j by simp [baseRs, pR]]
  exact chRs_get hj

/-- The entry's `Vec`'s stores: ghosts below `96`, within the node's first `368` bytes. -/
theorem entWs_ok {o : Nat} (ho : o + 24 ≤ 368) :
    (∀ q ∈ entWs o, ∀ j, q.2.1 = .var j → j < 96) ∧ ∀ q ∈ entWs o, q.1 + q.2.2 ≤ 368 := by
  refine ⟨fun q hq j hj => ?_, fun q hq => ?_⟩ <;>
    simp only [entWs, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    rcases hq with rfl | rfl | rfl
  all_goals first | (simp only [Sym.var.injEq] at hj; omega) | (simp only; omega)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A non-full parent's insert to `KL`**: the `memmove`s (`pi < n`), the entry's `Vec`. -/
theorem nf_kl (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmv : MemmoveSpec rt Sc) {cj w pi n : Nat} (hn : n < 11) (hok : okNF pi n = true)
    {ex : List HeapBlock} {D : BitVec 64 → Prop} {c91 c92 c95 : BitVec 64} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : r.At S (Clk pi n) (QI rt r cj w ex 0 D 89 n pi idF (ENF c91 c92 c95)) g st) :
    Eventually (step1 Host.exe)
      (r.In S (KL pi n) (QI rt r cj w ex 0 D 89 n pi (insF pi n) (ENF c91 c92 c95))) st := by
  simp only [okNF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hok
  obtain ⟨⟨hC, hK⟩, -⟩ := hok
  obtain ⟨l0, l1, hw, hP⟩ := m2_spec hC
  simp only [Bool.and_eq_true] at hP
  have hlv : LeavesOf [l0, l1] l1 := .inr ⟨l0, _, _, _, rfl, hP.1, @c330_dead⟩
  have hmp : ∀ d : MachineData, MemmovePre Sc d → DataRule rt (CopyMem Sc d) d →
      MemmovePre Sc d ∧ DataRule rt (CopyMem Sc d) d :=
    fun _ h1 h2 => ⟨h1, h2⟩
  have hpi : pi ≤ n := by obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hA.p; exact h
  by_cases hlt : pi < n
  · simp only [hlt, ↓reduceIte] at hP
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hK.resolve_left (not_not.mpr hlt)
    obtain ⟨la, hwa, hPa⟩ := m1_spec hk1
    obtain ⟨lb, hwb, hPb⟩ := m1_spec hk2
    obtain ⟨lc, hwc, hPc⟩ := m1_spec hk3
    have hE := entWs_ok (o := 96 + 24 * pi) (by omega)
    refine Eventually.bind (qi_call hr hS hSc hmv hmp (take_rs rfl) rfl hA (rX := 12) rfl
      (by omega) reg_clk hw hlv hP.2 (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by omega) (by omega)) fun st1 ⟨g1, hA1⟩ => ?_
    refine Eventually.bind (qi_call hr hS hSc hmv hmp (take_rs rfl) rfl hA1 (rX := 11) rfl
      le_rfl (reg_pR rfl) hwa (.inl rfl) hPa (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by omega) (by omega)) fun st2 ⟨g2, hA2⟩ => ?_
    refine Eventually.bind (qi_call hr hS hSc hmv hmp (take_rs rfl) rfl hA2 (rX := 11) rfl
      le_rfl (reg_pR rfl) hwb (.inl rfl) hPb hE.1 (fun q hq => (hE.2 q hq).trans (by omega))
      (by omega) (by omega) (by omega)) fun st3 ⟨g3, hA3⟩ => ?_
    have hI : okI pi n = true := okI_all n hn pi (by omega)
    have h4 := qi_leaf hr hS (take_rs rfl) rfl hA3 (rX := 11) rfl (by decide) hwc (.inl rfl) hPc
      (fun _ h => by cases h) (fun _ h => by cases h) (by omega) (rB := 11) rfl rfl rfl (by omega)
      (base_regions (take_rs rfl) (take_rs rfl) fun x hx =>
        Coll.gOf_none (σch_low _ _ _ x.1 (baseRs_low x hx)))
      (fun q hq hql => by
        rw [kl_len] at hql
        exact List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      (fun ns nR nT v d0 X hc hX hXa hXh hXL hRX hmap hE' => by
        have hl := hc.links
        have hel : X.edges.length = n + 1 := by
          rw [((hc.at0 X hX).2.2.2.2.2.2 hXh).1, hXL]
        refine fr_ins hl hX (e1 := pi + 1) (cnt := n - pi) (by omega) (kl_rs pi n)
          (fun x hx => ?_) ?_ (fun j hj => ?_)
        · simp only [pR, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨X, hX, by
                show X.a = gOf _ _ 89; rw [Coll.gOf_none (σch_low _ _ _ 89 (by decide))]; exact hXa,
              by rw [size_int hXh], hl.p_ne_a hX⟩
          · refine ⟨nR, hc.hR, by
                show nR.a = gOf _ _ 95; rw [Coll.gOf_none (σch_low _ _ _ 95 (by decide))]; exact hc.hRa,
              nR.size_ge, ?_⟩
            rw [hc.hRp]
            exact (hl.ne0 X hX).symm
        · simp only [pR, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
          rw [Coll.gOf_none (σch_low _ _ _ 89 (by decide)),
            Coll.gOf_none (σch_low _ _ _ 95 (by decide))]
          intro he
          have := hl.eq_of_a hX hc.hR (hXa.trans (he.trans hc.hRa.symm))
          rw [this] at hRX
          omega
        · rw [Coll.gOf_some (σch_at 11 (pi + 2) (n - pi) j hj)]
          have hI' : insOk (dropF (insF pi n) (insRs pi)) pi n = true := hI
          refine edge_load (e := pi + 2 + j) (by rw [hXa]; rfl) hmap (hc.at0 X hX) hXh
            (by omega) (by omega) fun t ht => ?_
          have := dropF_some (insOk_edge hI' (j := j) hj t ht)
          simp only [insF, hlt, ↓reduceIte] at this
          exact this)
      (fun j hj => kl_ch hj) rfl
    simp only [insF, hlt, ↓reduceIte]
    exact h4
  · have hpn : pi = n := by omega
    subst hpn
    simp only [hlt, ↓reduceIte] at hP
    have hE := entWs_ok (o := 96 + 24 * pi) (by omega)
    have h4 := qi_leaf hr hS (take_rs rfl) rfl hA (rX := 12) rfl (by decide) hw hlv
      (e0 := pi + 2) (cnt := 0) hP.2 hE.1 hE.2 (by omega) (rB := 11) rfl
      (by simp [KL, mk, chAl]) rfl (by omega)
      (base_regions (take_rs rfl) (take_rs rfl) fun x hx =>
        Coll.gOf_none (σch_low _ _ _ x.1 (baseRs_low x hx)))
      (fun q hq hql => by
        rw [kl_len] at hql
        exact List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      (fun ns nR nT v d0 X hc hX hXa hXh hXL hRX hmap hE' => by
        have hl := hc.links
        refine fr_ins hl hX (e1 := pi + 1) (cnt := 0) (by
            have := ((hc.at0 X hX).2.2.2.2.2.2 hXh).1; omega) (by rw [kl_rs, Nat.sub_self])
          (fun x hx => ?_) ?_ (fun j hj => absurd hj (Nat.not_lt_zero _))
        · simp only [pR, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨X, hX, by
                show X.a = gOf _ _ 89; rw [Coll.gOf_none (σch_low _ _ _ 89 (by decide))]; exact hXa,
              by rw [size_int hXh], hl.p_ne_a hX⟩
          · refine ⟨nR, hc.hR, by
                show nR.a = gOf _ _ 95; rw [Coll.gOf_none (σch_low _ _ _ 95 (by decide))]; exact hc.hRa,
              nR.size_ge, ?_⟩
            rw [hc.hRp]
            exact (hl.ne0 X hX).symm
        · simp only [pR, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
          rw [Coll.gOf_none (σch_low _ _ _ 89 (by decide)),
            Coll.gOf_none (σch_low _ _ _ 95 (by decide))]
          intro he
          have := hl.eq_of_a hX hc.hR (hXa.trans (he.trans hc.hRa.symm))
          rw [this] at hRX
          omega)
      (fun j hj => absurd hj (Nat.not_lt_zero _)) rfl
    simp only [insF, hlt, ↓reduceIte]
    exact h4

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
