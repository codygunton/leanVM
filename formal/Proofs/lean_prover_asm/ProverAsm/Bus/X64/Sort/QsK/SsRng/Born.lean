module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Table
public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Walks
public import ProverAsm.Bus.X64.Sort.QsK.SsLoc

/-!
# `quicksort<Range<usize>>`'s small sort: into the frame's top

From the cuts `top388`, `top285`, `topRp` that `to_top` gives, the edges that run no code and place the born
regions: `to_s2` (`v[0]`, `v[h]`, the scratch's `[0]` and `[h]`), `to_s8` (`v[0, 4)`), `to_rp` (the spill). With
them the addresses the cuts' aliases name (`rspR_eq`, `ev_hS`), the parts of the slice and the stack (`vL`, `spL`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss ProverAsm.Bus.X64.Sort.QsK.SsF
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins ev_ptr0 ev_shr1)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Addresses -/

/-- RSP, from the frame's top: `32` below the scratch. -/
theorem rspR_eq (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-808) + BitVec.ofNat 64 32 = sp m0 := by
  rw [← sp_eq, BitVec.add_assoc]
  congr 1

/-- The spill, from the frame's top: `24` below the scratch. -/
theorem spill_eq (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-800) = sp m0 - BitVec.ofNat 64 24 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  congr 1

section
variable [Kraken.Labels] {E : Env} {n : Nat}

/-- `h = n / 2`. -/
theorem ev_hS (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : hS.eval E = BitVec.ofNat 64 (n / 2) := by
  show (Sym.bin .shr .W64 (.var 21) (.lit 1)).eval E = _
  rw [ev_shr1, ev_var, h21]
  apply BitVec.eq_of_toNat_eq
  rw [Coarsen.floor_half, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

/-- `16 x`. -/
theorem ev_sh4 {x : Sym} {h : Nat} (hx : x.eval E = BitVec.ofNat 64 h) (hh : h < 2 ^ 60) :
    (sh4 x).eval E = BitVec.ofNat 64 (16 * h) :=
  ev_shl4 hx hh

/-- `alignFact r 16`: region `r`'s base 16-aligned. -/
theorem alignR {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    (hal : b.toNat % 16 = 0) : ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  show (BinOp.apply .and .W64 ((Sym.ptr r 0).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [show (Sym.ptr r 0).eval env = b + BitVec.ofInt 64 0 by show env.base r + _ = _; rw [Env.base_eq hb]]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The scratch's area: `848` bytes below the entry's RSP, from the spill on. -/
abbrev D : Nat := 848

/-- `cur`'s element `j`, a part of the slice. -/
abbrev vL (pre : List T) (j : Nat) : Loc := .sl (16 * (pre.length + j))

/-- The scratch's byte `o`, a part of the scratch's area. -/
abbrev spL (o : Nat) : Loc := .stk (24 + o)

omit [Host] in
theorem vL_addr (pre : List T) (j : Nat) : (vL pre j).addr m0 D = el (vC m0 pre) j := by
  show reg m0 .rdi + _ = reg m0 .rdi + BitVec.ofNat 64 (16 * pre.length) + _
  rw [addr_add, Nat.mul_add]

omit [Host] in
theorem spL_addr (o : Nat) : (spL o).addr m0 D = sp m0 + BitVec.ofNat 64 o := by
  show rspOf m0 - BitVec.ofNat 64 848 + BitVec.ofNat 64 (24 + o) = rspOf m0 - BitVec.ofNat 64 824 + _
  rw [← addr_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc (rspOf m0)]
  congr 1

/-- A cut's facts for `σc`, `pre`, `cur`, its regions in `cur` or the scratch's area: the table's. -/
theorem At.of {c : Cut2} {P : RtState → List T → List T → (Nat → BitVec 64) → MachineData → Prop} {σc : RtState}
    {pre cur : List T} (h : AtQ 16 F' k S σ xs m0 c (P σc pre cur) g st ∧ Parts D xs m0 pre c g) :
    AtQ 16 F' k S σ xs m0 c (At xs m0 c P) g st :=
  AtQ.withP h.1 ⟨σc, pre, cur, h.1.p, h.2⟩

/-- The scratch `16`-aligned. -/
theorem sp_align16 (hpre : Pre LeR rt S L σ xs m0) (hS : rng.F ≤ S) : (sp m0).toNat % 16 = 0 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hF : rng.F = 864 := rfl
  have := pre_align hpre.1.1
  rw [sp_toNat (by omega)]
  omega

/-- **Below `8` elements, into `s2`**: from the frame's top at `388`, `v[0]`, `v[h]`, the scratch's `[0]` and `[h]`
born. -/
theorem to_s2 (hpre : Pre LeR rt S L σ xs m0) (hS : rng.F ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 16 F' k S σ xs m0 top388 P g st) {pre cur : List T} (hAp : Parts D xs m0 pre top388 g)
    {σc : RtState} (hlen : pre.length + cur.length = xs.length) (h2 : 2 ≤ cur.length) (h8 : cur.length < 8)
    (e20 : g 20 = vC m0 pre) (e21 : g 21 = BitVec.ofNat 64 cur.length) (e31 : g 31 = BitVec.ofNat 64 (hl cur))
    (hB : Base LeR rt S σ xs m0 σc pre cur st.data) (hv : EAt st.data (vC m0 pre) cur) :
    AtQ 16 F' k S σ xs m0 s2 (fact rt S σ xs m0 3) (gOf (σOf s2 top388.S) (top388.envAt k g st.data)) st := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hlb := len_bound hpre
  have hF : rng.F = 864 := rfl
  have hh : hl cur = cur.length / 2 := rfl
  set E := top388.envAt k g st.data with hE
  set g' := gOf (σOf s2 top388.S) E with hg'
  have b17 : g 17 = rspOf m0 - BitVec.ofNat 64 F' := base_fr hA
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F', F' + 8) := by
    show some (g 17, F' + 8) = _; rw [b17]
  have gv : ∀ j x, (j, x) ∈ idG [20, 21, 31] ++ [(25, .bin .add .W64 (.var 20) (sh4 (.var 31))),
      (26, .ptr 0 (-776)), (27, Ss.addL (spAdd (sh4 (.var 31))) 32)] → g' j = x.eval E :=
    fun j x hj => by rw [hg', gOf, sv_of_gsOk gTS2 hj]
  have g20 : g' 20 = vC m0 pre := (gv 20 (.var 20) (by simp)).trans e20
  have g21 : g' 21 = BitVec.ofNat 64 cur.length := (gv 21 (.var 21) (by simp)).trans e21
  have g31 : g' 31 = BitVec.ofNat 64 (hl cur) := (gv 31 (.var 31) (by simp)).trans e31
  have s31 : (sh4 (.var 31)).eval E = BitVec.ofNat 64 (16 * hl cur) :=
    ev_sh4 (show (Sym.var 31).eval E = _ from e31) (by omega)
  have g25 : g' 25 = el (vC m0 pre) (hl cur) := by
    rw [gv 25 (.bin .add .W64 (.var 20) (sh4 (.var 31))) (by simp)]
    show g 20 + (sh4 (.var 31)).eval E = _
    rw [e20, s31]
  have g26 : g' 26 = sp m0 := by
    rw [gv 26 (.ptr 0 (-776)) (by simp), ev_ptr0 h0, sp_eq]
  have g27 : g' 27 = el (sp m0) (hl cur) := by
    rw [gv 27 (Ss.addL (spAdd (sh4 (.var 31))) 32) (by simp)]
    show (Sym.ptr 0 (-808)).eval E + (sh4 (.var 31)).eval E + BitVec.ofNat 64 32 = _
    rw [ev_ptr0 h0, s31, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * hl cur)), ← BitVec.add_assoc,
      rspR_eq]
  have hl' : (pre ++ cur).length = xs.length := by simpa using hlen
  refine At.of (to_topL (D := D) (P' := PS2 LeR rt S σ xs m0 σc pre cur) (locs := [(vL pre 0, 16), (vL pre (hl cur), 16), (spL 0, 16), (spL (16 * hl cur), 16)])
    hpre (by omega) hA rfl rfl hAp hA.m hA.pc okTS2 rfl rfl (fun r h1 h2 => by simp [s2] at h2 ⊢; omega) ?_
    ⟨?_, ?_⟩ ?_ ?_ ?_)
  · show [(g' 20, 16), (g' 25, 16), (g' 26, 16), (g' 27, 16)] = _
    simp only [List.map_cons, List.map_nil, vL_addr, spL_addr, g20, g25, g26, g27, el_zero, BitVec.add_zero]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hD : D = 848 := rfl
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [Loc.Disj, s2] at hro ⊢; omega
  · intro q hq
    set E2 := s2.envAt k g' st.data with hE2
    have h02 : E2.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F', F' + 8) := by
      have : g' 17 = g 17 := by rw [hg', gOf, sv_low2 okTS2 (by decide)]; rfl
      show some (g' 17, F' + 8) = _; rw [this, b17]
    have v31 : (Sym.var 31).eval E2 = BitVec.ofNat 64 (hl cur) := g31
    have bj : ∀ r j, E2.regions[r]? = some (g' j, 16) → E2.base r = g' j := fun r j h => Env.base_eq h
    simp only [s2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · show g' 20 = E2.base 1 + BitVec.ofInt 64 0
      rw [bj 1 20 rfl]; exact (BitVec.add_zero _).symm
    · show g' 20 + (sh4 (.var 31)).eval E2 = E2.base 2 + BitVec.ofInt 64 0
      rw [bj 2 25 rfl, ev_sh4 v31 (by omega), g20, g25]; exact (BitVec.add_zero _).symm
    · show (Sym.ptr 0 (-776)).eval E2 = E2.base 3 + BitVec.ofInt 64 0
      rw [ev_ptr0 h02, bj 3 26 rfl, g26, sp_eq]; exact (BitVec.add_zero _).symm
    · show (Sym.ptr 0 (-768)).eval E2 = E2.base 3 + BitVec.ofInt 64 8
      rw [ev_ptr0 h02, bj 3 26 rfl, g26, sp_w8]
    · show (Sym.ptr 0 (-808)).eval E2 + (sh4 (.var 31)).eval E2 = E2.base 4 + BitVec.ofInt 64 (-32)
      rw [ev_ptr0 h02, bj 4 27 rfl, g27, ev_sh4 v31 (by omega), ← rspR_eq]
      show _ = _ + BitVec.ofNat 64 32 + BitVec.ofNat 64 (16 * hl cur) + BitVec.ofInt 64 (-32)
      rw [BitVec.add_assoc (_ + BitVec.ofNat 64 32), BitVec.add_comm (BitVec.ofNat 64 (16 * hl cur)),
        ← BitVec.add_assoc, BitVec.add_assoc _ (BitVec.ofNat 64 32),
        show BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]
  · intro q hq
    simp only [s2, top388, top, shrinkC, frOnly, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine alignR (show (s2.envAt k g' st.data).regions[3]? = some (g' 26, 16) from rfl) ?_
    rw [g26]; exact sp_align16 hpre hS
  · exact ⟨hB, ⟨g20, g21, by omega⟩, h2, h8, hv, g31⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
