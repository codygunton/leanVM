module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Entry
public import ProverAsm.Bus.X64.Sort.SmallP.Entry

/-!
# `quicksort<(usize, usize)>`'s small sort: from `ss`

`ss_step`: below `2` elements the return, the slice sorted as it is; below `8`, `s2`, the frame seen as its top
(`Qs.AtQ.shrink`) and the scratch's `[0]` and `[h]` born; from `16`, the two `sort8_stable` calls, then `lp` or `rp`;
from `8`, the inlined `sort4_stable`s at `357`, then `lp` or `rp`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {E : Env} {n : Nat}

/-- `h = n / 2`. -/
theorem ev_hS (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : hS.eval E = BitVec.ofNat 64 (n / 2) := by
  show (Sym.bin .shr .W64 (.var 21) (.lit 1)).eval E = _
  rw [ev_shr1, ev_var, h21]
  apply BitVec.eq_of_toNat_eq
  rw [Coarsen.floor_half, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The scratch's element `j` in the stack below the frame's top. -/
theorem sp_inStk (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {j : Nat} (hj : 16 * j + 16 ≤ 776) :
    InStk F' S m0 (el (sp m0) j) 16 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF : uu.F = 848 := rfl
  exact ⟨S - 824 + 16 * j, by simp only [F']; omega, sp_stack (show 824 ≤ S by omega) hS0 hS1 (by omega)⟩

omit [Host] in
/-- `cur`'s element `j` in the slice. -/
theorem cur_inSl {pre cur : List T} (hlen : pre.length + cur.length = xs.length) {j n : Nat}
    (hj : 16 * j + n ≤ 16 * cur.length) : InSl 16 xs m0 (el (vC m0 pre) j) n :=
  ⟨16 * (pre.length + j), by rw [← hlen]; omega, by
    show reg m0 .rdi + BitVec.ofNat 64 (16 * pre.length) + BitVec.ofNat 64 (16 * j) = _
    rw [addr_add, Nat.mul_add]⟩

omit [Host] in
/-- `16` up, then down. -/
theorem add16 (x y : BitVec 64) : x + y = x + BitVec.ofNat 64 16 + y + BitVec.ofInt 64 (-16) := by
  rw [BitVec.add_assoc x, BitVec.add_comm (BitVec.ofNat 64 16) y, ← BitVec.add_assoc,
    BitVec.add_assoc _ (BitVec.ofNat 64 16), show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 by decide,
    BitVec.add_zero]

omit [Host] in
/-- A region of a cut with five, past the frame. -/
theorem get5 {α : Type} {x0 x1 x2 x3 x4 y : α} {r : Nat} (hr : 1 ≤ r) (h : [x0, x1, x2, x3, x4][r]? = some y) :
    (r = 1 ∧ y = x1) ∨ (r = 2 ∧ y = x2) ∨ (r = 3 ∧ y = x3) ∨ (r = 4 ∧ y = x4) := by
  rcases r with _ | _ | _ | _ | _ | r <;> simp_all

/-- **Below `8` elements, into `s2`**: from the frame's top at `530`, `v[0]`, `v[h]`, the scratch's `[0]` and `[h]`
born. -/
theorem to_s2 (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 16 F' k S σ xs m0 top530 P g st) {σc : RtState} {pre cur : List T}
    (hlen : pre.length + cur.length = xs.length) (h2 : 2 ≤ cur.length) (h8 : cur.length < 8)
    (e20 : g 20 = vC m0 pre) (e21 : g 21 = BitVec.ofNat 64 cur.length) (e31 : g 31 = BitVec.ofNat 64 (hl cur))
    (hB : Base rt S σ xs m0 σc pre cur st.data) (hv : EAt st.data (vC m0 pre) cur) :
    AtQ 16 F' k S σ xs m0 s2 (fun g d => ∃ σc pre cur, PS2 rt S σ xs m0 σc pre cur g d)
      (gOf (σOf s2 top530.S) (top530.envAt k g st.data)) st := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hlb := len_bound hpre
  have hh : hl cur = cur.length / 2 := rfl
  set E := top530.envAt k g st.data with hE
  set g' := gOf (σOf s2 top530.S) E with hg'
  have b17 : g 17 = rspOf m0 - BitVec.ofNat 64 F' := base_fr hA
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F', F' + 8) := by
    show some (g 17, F' + 8) = _; rw [b17]
  have g20 : g' 20 = vC m0 pre := by rw [hg', gOf, σTS2]; exact e20
  have g21 : g' 21 = BitVec.ofNat 64 cur.length := by rw [hg', gOf, σTS2]; exact e21
  have g31 : g' 31 = BitVec.ofNat 64 (hl cur) := by rw [hg', gOf, σTS2]; exact e31
  have g25 : g' 25 = el (vC m0 pre) (hl cur) := by
    rw [hg', gOf, σTS2]
    show g 20 + (sh4 (.var 31)).eval E = _
    rw [e20, ev_sh4 (h := hl cur) (show (Sym.var 31).eval E = _ from e31) (by omega)]
  have g26 : g' 26 = sp m0 := by
    rw [hg', gOf, σTS2]
    show (Sym.ptr 0 (-776)).eval E = _
    rw [ev_ptr0 h0, sp_eq]
  have g27 : g' 27 = el (sp m0) (hl cur) := by
    have s27 : sv (σOf s2 top530.S) 27 = .bin .add .W64 (.bin .add .W64 rspS (sh4 (.var 31))) (.lit 16) := by
      rw [σTS2]; rfl
    rw [hg', gOf, s27, ev_add, ev_add, rspS, ev_ptr0 h0, ev_sh4 (h := hl cur) (show (Sym.var 31).eval E = _ from e31)
      (by omega), ev_lit, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * hl cur)), ← BitVec.add_assoc, rsp_eq]
  have hR : s2.regions g' = [(g' 17, F' + 8), (g' 20, 16), (g' 25, 16), (g' 26, 16), (g' 27, 16)] := rfl
  have hsl0 := cur_inSl (m0 := m0) hlen (j := 0) (n := 16) (by omega)
  have hslh := cur_inSl (m0 := m0) hlen (j := hl cur) (n := 16) (by omega)
  have hF : uu.F = 848 := rfl
  have e0 : sp m0 = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 824) := by
    have := sp_stack (m0 := m0) (S := S) (by omega) hS0 hS1 (j := 0) (by omega)
    rwa [show el (sp m0) 0 = sp m0 from BitVec.add_zero _, Nat.mul_zero, Nat.add_zero] at this
  have eh : el (sp m0) (hl cur) = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 824 + 16 * hl cur) := by
    rw [e0]; exact addr_add _ _ _
  have hst0 : InStk F' S m0 (sp m0) 16 := ⟨S - 824, by simp only [F']; omega, e0⟩
  have hsth : InStk F' S m0 (el (sp m0) (hl cur)) 16 := ⟨S - 824 + 16 * hl cur, by simp only [F']; omega, eh⟩
  rw [show el (vC m0 pre) 0 = vC m0 pre from BitVec.add_zero _] at hsl0
  have ap34 := InStk.apart (F := F') (sz := 16) hpre (o := S - 824) (n := 16) (n2 := 16) (j := 16 * hl cur)
    (by simp only [F']; omega) (by omega)
  refine to_cutS (B := s2) hpre (show F' ≤ S from le_trans (by decide) hS) hA rfl
    (fun q hq => List.mem_singleton.mp hq) hA.m hA.pc okTS2 (fun q hq => by cases hq) rfl rfl
    (by rw [gOf, σTS2]; rfl) ?_ ?_ ?_ ?_ ?_
  · intro r hr b n hb
    rw [hR] at hb
    rcases get5 hr hb with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · rw [g20]; exact (regOk_of_sl hpre hsl0 (by omega) (by decide)).s
    · rw [g25]; exact (regOk_of_sl hpre hslh (by omega) (by decide)).s
    · rw [g26]; exact regOk_of_stk hpre hst0 (by omega) (by decide)
    · rw [g27]; exact regOk_of_stk hpre hsth (by omega) (by decide)
  · have cls : ∀ r b n, 1 ≤ r → (s2.regions g')[r]? = some (b, n) → n = 16 ∧
        ((r ∈ s2.ro ∧ InSl 16 xs m0 b 16) ∨ (r = 3 ∧ b = sp m0) ∨ (r = 4 ∧ b = el (sp m0) (hl cur))) := by
      intro r b n hr hb
      rw [hR] at hb
      rcases get5 hr hb with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, .inl ⟨by decide, by rw [g20]; exact hsl0⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, .inl ⟨by decide, by rw [g25]; exact hslh⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, .inr (.inl ⟨rfl, g26⟩)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, .inr (.inr ⟨rfl, g27⟩)⟩
    intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro
    obtain ⟨rfl, c1⟩ := cls r b n hr hb
    obtain ⟨rfl, c2⟩ := cls r2 b2 n2 hr2 hb2
    rcases c1 with ⟨h1, s1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases c2 with ⟨h2, s2'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hro.elim (· h1) (· h2)) id
      · exact (InSl.apart_stk hpre s1 hst0).1
      · exact (InSl.apart_stk hpre s1 hsth).1
    · rcases c2 with ⟨h2, s2'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (InSl.apart_stk hpre s2' hst0).2
      · exact absurd rfl hne
      · rw [eh, e0]; exact ap34.1
    · rcases c2 with ⟨h2, s2'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (InSl.apart_stk hpre s2' hsth).2
      · rw [eh, e0]; exact ap34.2
      · exact absurd rfl hne
  · intro q hq
    set E2 := s2.envAt k g' st.data with hE2
    have h02 : E2.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F', F' + 8) := by
      have : g' 17 = g 17 := by rw [hg', gOf, σTS2]; rfl
      show some (g' 17, F' + 8) = _; rw [this, b17]
    have v31 : (Sym.var 31).eval E2 = BitVec.ofNat 64 (hl cur) := g31
    have bj : ∀ r j, E2.regions[r]? = some (g' j, 16) → E2.base r = g' j := fun r j h => Env.base_eq h
    have z : BitVec.ofInt 64 0 = 0#64 := rfl
    simp only [s2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · rw [ev_var, bj 1 20 rfl, z, BitVec.add_zero]; rfl
    · rw [ev_add, ev_var, ev_sh4 v31 (by omega), bj 2 25 rfl, z, BitVec.add_zero, g25, show E2.vars 20 = g' 20 from rfl,
          g20]
    · rw [ev_ptr0 h02, bj 3 26 rfl, g26, sp_eq, z, BitVec.add_zero]
    · rw [ev_ptr0 h02, bj 3 26 rfl, g26, sp_w8]
    · rw [spAdd, ev_add, rspS, ev_ptr0 h02, ev_sh4 v31 (by omega), bj 4 27 rfl, g27, ← rsp_eq]
      exact add16 _ _
  · intro q hq
    simp only [s2, top530, top, shrinkC, frOnly, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine align3 (show (s2.envAt k g' st.data).regions[3]? = some (g' 26, 16) from rfl) ?_
    rw [g26, sp, rsp_sub (show 824 ≤ (rspOf m0).toNat from le_trans (le_trans (by decide) hS) hS0)]
    have := pre_align hpre.1.1
    omega
  · exact ⟨σc, pre, cur, hB, ⟨g20, g21, by omega⟩, h2, h8, hv, g31⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
