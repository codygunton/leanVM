module

public import ProverAsm.Bus.X64.Sort.SmallE.Facts

/-!
# `small_sort_general<(usize, F192)>`: the entry

`entry_step`: below `2` elements the return, the slice sorted as it is; else the presort, from `8` elements `s8`,
below `s2`, the locals and the scratch's two halves' regions born on the stack below the frame (`fresh_parts`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

/-- `h = n / 2`. -/
theorem ev_hS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    hS.eval E = BitVec.ofNat 64 (n / 2) := by
  show (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = _
  rw [ev_shr1, ev_var, h4]
  apply BitVec.eq_of_toNat_eq
  rw [Coarsen.floor_half, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega)]

/-- `32 i`, as `x32` computes it from `i`. -/
theorem ev_x32n {x : Sym} {i : Nat} (h : x.eval E = BitVec.ofNat 64 i) :
    (x32 x).eval E = BitVec.ofNat 64 (32 * i) := by
  show BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 5) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show (BitVec.setWidth 8 5#64).toNat &&& 63 = 5 by decide, Nat.mod_mul_mod, Nat.mul_comm]

/-- `32 h`. -/
theorem ev_x32hS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (x32 hS).eval E = BitVec.ofNat 64 (32 * (n / 2)) :=
  ev_x32n (ev_hS h4 hn)

theorem ev_addS (x y : Sym) : (addS x y).eval E = x.eval E + y.eval E := ev_add x y

/-- `x + c`. -/
theorem ev_addL (x : Sym) (c : Nat) : (addL x c).eval E = x.eval E + BitVec.ofNat 64 c := by
  rw [addL, ev_add, ev_lit]

/-- `c + x`. -/
theorem ev_addF (c : Nat) (x : Sym) : (addF c x).eval E = BitVec.ofNat 64 c + x.eval E := by
  rw [addF, ev_addS, ev_lit]

/-- `x - c`. -/
theorem ev_subL (x : Sym) (c : Nat) : (subL x c).eval E = x.eval E + BitVec.ofNat 64 (2 ^ 64 - c) := ev_addL x _

end

/-- The locals, `1608` bytes below the frame's base. -/
theorem lc_eq (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-1608) = lc m0 := by
  rw [lc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The scratch, `1544` bytes below the frame's base. -/
theorem sp_eq (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-1544) = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The scratch, `64` bytes past the locals. -/
theorem sp_lc (m0 : MachineData) : sp m0 = lc m0 + BitVec.ofNat 64 64 := by
  rw [sp, lc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- Element `j` of the scratch, from the locals. -/
theorem el_sp (m0 : MachineData) (j : Nat) : el (sp m0) j = lc m0 + BitVec.ofNat 64 (64 + 32 * j) := by
  rw [sp_lc]; exact addr_add _ _ _

/-- An element `j` past `o`. -/
theorem el_add (v : BitVec 64) (o j : Nat) : el v o + BitVec.ofNat 64 (32 * j) = el v (o + j) := by
  rw [addr_add]; congr 2; ring

theorem el0 (b : BitVec 64) : el b 0 = b := BitVec.add_zero b

section
variable [Kraken.Labels] {E : Env} {m0 : MachineData}

/-- RSP: the locals. -/
theorem ev_spS (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) : spS.eval E = lc m0 := by
  rw [spS, ev_ptr0 h0, lc_eq]

/-- The scratch. -/
theorem ev_sc (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) :
    (Sym.ptr 0 (-1544)).eval E = sp m0 := by
  rw [ev_ptr0 h0, sp_eq]

/-- `v[h]`'s address. -/
theorem ev_vH {n : Nat} (h5 : E.vars 5 = reg m0 .rdi) (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    vH.eval E = el (reg m0 .rdi) (n / 2) := by
  show (Sym.bin .add .W64 (.var 5) (x32 hS)).eval E = _
  rw [ev_add, ev_var, h5, ev_x32hS h4 hn]

/-- RSP plus `32 h`. -/
theorem ev_spH {n : Nat} (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    spH.eval E = lc m0 + BitVec.ofNat 64 (32 * (n / 2)) := by
  show (Sym.bin .add .W64 spS (x32 hS)).eval E = _
  rw [ev_add, ev_spS h0, ev_x32hS h4 hn]

/-- The scratch's `[h]`, as the presort's edge forms it. -/
theorem ev_spH64 {n : Nat} (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (addL spH 64).eval E = el (sp m0) (n / 2) := by
  rw [ev_addL, ev_spH h0 h4 hn, el_sp, BitVec.ofNat_add]
  ac_rfl

/-- The scratch's `[h]`, as the merge's and the right half's edges form it. -/
theorem ev_scH {n : Nat} (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    scH.eval E = el (sp m0) (n / 2) := by
  rw [scH, ev_addS, ev_lit, ev_spH h0 h4 hn, el_sp, BitVec.ofNat_add]
  ac_rfl

end

/-! ## The stack -/

section
variable {m0 : MachineData} {S : Nat}

/-- The locals as a byte of the stack below the frame. -/
theorem lc_stack (hS : 1656 ≤ S) (hS0 : S ≤ (rspOf m0).toNat) :
    lc m0 = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 1656) := by
  apply BitVec.eq_of_toNat_eq
  rw [lc, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0, rsp_sub (by omega)]
  omega

theorem lc_toNat (hS0 : 1656 ≤ (rspOf m0).toNat) : (lc m0).toNat = (rspOf m0).toNat - 1656 :=
  rsp_sub hS0

/-- A byte of the locals or the scratch, as a number. -/
theorem lc_add_toNat (hS0 : 1656 ≤ (rspOf m0).toNat) {o : Nat} (ho : o ≤ 1656) :
    (lc m0 + BitVec.ofNat 64 o).toNat = (lc m0).toNat + o := by
  have := (rspOf m0).isLt
  exact toNat_add_ofNat _ _ (by rw [lc_toNat hS0]; omega)

/-- The locals are 16-aligned. -/
theorem lc_align (hal : (rspOf m0).toNat % 16 = 8) (hS0 : 1656 ≤ (rspOf m0).toNat) : (lc m0).toNat % 16 = 0 := by
  rw [lc_toNat hS0]; omega

/-- Two ranges of the locals and the scratch, apart. -/
theorem lc_apart (hS0 : 1656 ≤ (rspOf m0).toNat) {o1 n1 o2 n2 : Nat} (h1 : o1 + n1 ≤ 1608) (h2 : o2 + n2 ≤ 1608)
    (h : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) :
    Apart (lc m0 + BitVec.ofNat 64 o1) n1 (lc m0 + BitVec.ofNat 64 o2) n2 := by
  unfold Apart
  rw [lc_add_toNat hS0 (by omega), lc_add_toNat hS0 (by omega)]
  omega

end

/-- `alignFact r 16`: region `r`'s base 16-aligned. -/
theorem alignR [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    (hal : b.toNat % 16 = 0) : ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  show (BinOp.apply .and .W64 ((Sym.ptr r 0).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [show (Sym.ptr r 0).eval env = b + BitVec.ofInt 64 0 by show env.base r + _ = _; rw [Env.base_eq hb]]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable [Kraken.Labels] (env : Env) (c : SBool)

/-- A comparison's element offset, `0` or `32`. -/
theorem ev_o32 : (o32 c).eval env = if c.eval env then BitVec.ofNat 64 32 else 0#64 := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 5) = _
  cases c.eval env <;> decide

theorem ev_o32t : (o32t c).eval env = if c.eval env then BitVec.ofNat 64 32 else 0#64 := by
  show BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 5) = _
  cases c.eval env <;> decide

/-- `d`'s offset: `64` or `96`. -/
theorem ev_o32x : (o32x c).eval env = if c.eval env then BitVec.ofNat 64 64 else BitVec.ofNat 64 96 := by
  show BinOp.apply .shl .W32 (BinOp.apply .xor .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 5) = _
  cases c.eval env <;> decide

/-- `sort4_stable`'s bounds: each offset below its load's limit. -/
theorem bdG_ok (r : Nat) : ∀ q ∈ bdG r, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bdG, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show ((o32 (c1 r)).eval env).toNat < 33
    rw [ev_o32]; split <;> decide
  · show ((o32 (.not (c1 r))).eval env).toNat < 33
    rw [ev_o32]; split <;> decide
  · show ((o32t (c2 r)).eval env).toNat < 33
    rw [ev_o32t]; split <;> decide
  · show ((o32x (c2 r)).eval env).toNat < 97
    rw [ev_o32x]; split <;> decide

end

/-- The frame's range in two environments with one frame. -/
theorem frD_move [Kraken.Labels] {env env' : Env} {a : BitVec 64} {b : BitVec 64}
    (h : env.regions[0]? = some (b, 56)) (h' : env'.regions[0]? = some (b, 56)) (ha : InLim env frD a) :
    InLim env' frD a := by
  obtain ⟨q, hq, b1, n1, hb1, h1, h2⟩ := ha
  simp only [frD, List.mem_singleton] at hq
  subst hq
  rw [h, Option.some.injEq, Prod.mk.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  exact ⟨_, List.mem_singleton_self _, _, _, h', h1, h2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- Where a run ends. -/
abbrev DoneP (rt : Runtime) (S : Nat) (σ : RtState) (xs : List TE) (m0 : MachineData) : MachineState → Prop :=
  Done rt S σ UsizeEAt 32 (List.Pairwise LeE) xs m0

/-- The length, as the entry has it. -/
theorem rsi_eq (hpre : Pre rt S σ xs m0) : reg m0 .rsi = BitVec.ofNat 64 xs.length := by
  rw [← hpre.1.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre rt S σ xs m0) : 32 * xs.length < 2 ^ 64 := by
  have := slice_end hpre.1; omega

/-- The stack's bounds, with the locals'. -/
theorem stk (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) :
    1664 ≤ (rspOf m0).toNat ∧ S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨h0, h1⟩ := stack_bounds hpre.1
  exact ⟨by omega, h0, h1⟩

/-- Element `i` of the slice, as a number. -/
theorem el_v_toNat (hpre : Pre rt S σ xs m0) {i : Nat} (hi : i ≤ xs.length) :
    (el (reg m0 .rdi) i).toNat = (reg m0 .rdi).toNat + 32 * i :=
  slice_addr hpre.1 (by omega)

/-- The slice, the one area of the cuts' regions not born. -/
theorem slice_area (hpre : Pre rt S σ xs m0) :
    ∀ x ∈ [(reg m0 .rdi, 32 * xs.length)], OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 := fun x hx => by
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨(slice_facts hpre.1).1, ElemsAt.mapped usizeEAt_mapped hpre.1.2.1⟩

/-- **At the entry.** -/
theorem entry_at' (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) :
    AtP k S xs m0 entry (fun _ d => d.df = false) (g0 m0 48) ⟨m0, Host.addrOf k⟩ :=
  have h := entry_at (k := k) hpre.1 (show 48 ≤ S by omega)
  ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame.mono fun _ ha => ha.elim (fun h => absurd h noLim0) .inr, h.outer,
    h.born, h.p⟩

/-- **The runtime and the slice across a leaf** that writes the frame only. -/
theorem base_leaf (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, 56))
    (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem) (hv : EAt st.data (reg m0 .rdi) xs)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy limF = true) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs := by
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre.1 (show 48 ≤ S by omega) usizeEAt_local hA hrs0 hm hw rfl hinv rfl hv
  exact ⟨⟨hm.df.trans hdf, hinv'⟩, hv'⟩

/-! ## New regions -/

/-- **A cut's regions are new at an edge**: past the frame, those not born element ranges of the slice, the born ones
in the locals and the scratch. -/
theorem fresh_parts (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (hx : ∀ r b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) → 0 < n ∧
      (r ∉ B.born → ∃ i, 32 * i + n ≤ 32 * xs.length ∧ b = el (reg m0 .rdi) i) ∧
      (r ∈ B.born → ∃ o, o + n ≤ 1608 ∧ b = lc m0 + BitVec.ofNat 64 o))
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → (r ∈ B.born ↔ r2 ∈ B.born) →
      Apart b n b2 n2) :
    Fresh2 m0 d (Out S 48 m0) B g' 1 := by
  obtain ⟨-, hS0, -⟩ := stk hpre hSt
  refine fresh_born hpre.1 (show 48 ≤ S by omega) (slice_area hpre) hk h0 (fun r b n hr hb => ?_) hap
  obtain ⟨hn, h1, h2⟩ := hx r b n hr hb
  refine ⟨hn, fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := h1 h
    exact ⟨_, List.mem_singleton_self _, 32 * i, hi, rfl⟩
  · obtain ⟨o, ho, rfl⟩ := h2 h
    exact ⟨S - 1656 + o, by omega, by rw [lc_stack (by omega) hS0]; exact addr_add _ _ _⟩

/-! ## The presort cuts' regions -/

/-- A presort cut's regions: the frame, `v[0..)`, `v[h..)`, the scratch's `[0..)` and `[h..)`; then the locals
(when `L`) and elements at the ghosts `gs`. -/
abbrev rsS (sz : Nat) (L : Bool) (gs : List Nat) : List (Nat × Nat) :=
  [fr, (5, sz), (19, sz), (20, sz), (21, sz)] ++ ((if L then [(18, 64)] else []) ++ gs.map (·, 32))

/-- A presort cut's regions in its environment. -/
theorem regs_s {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {sz : Nat} {rest : List (Nat × Nat)}
    (hrs : B.rs = [fr, (5, sz), (19, sz), (20, sz), (21, sz)] ++ rest) :
    (B.envAt k g' d).regions[0]? = some (g' 17, 56) ∧ (B.envAt k g' d).regions[1]? = some (g' 5, sz) ∧
      (B.envAt k g' d).regions[2]? = some (g' 19, sz) ∧ (B.envAt k g' d).regions[3]? = some (g' 20, sz) ∧
      (B.envAt k g' d).regions[4]? = some (g' 21, sz) := by
  have h : ∀ r, (B.envAt k g' d).regions[r]? = (B.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get B.toCut g'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [h, hrs]; rfl)

omit [Host] in
/-- Where a presort cut's region lies: an element range of the slice, or a born part of the locals and the scratch
at its offset `o`. -/
theorem s_where {B : Cut2} {g' : Nat → BitVec 64} {sz : Nat} {L : Bool} {gs : List Nat}
    (hrs : B.rs = rsS sz L gs) (hborn : B.born = [3, 4] ++ (if L then [5] else [])) (hsz : 32 ≤ sz)
    (hn : 32 * hl xs + sz ≤ 32 * xs.length) (g5 : g' 5 = reg m0 .rdi) (g18 : L → g' 18 = lc m0)
    (g19 : g' 19 = el (reg m0 .rdi) (hl xs)) (g20 : g' 20 = sp m0) (g21 : g' 21 = el (sp m0) (hl xs))
    (hgs : ∀ j ∈ gs, ∃ i < xs.length, g' j = el (reg m0 .rdi) i) {r : Nat} {b : BitVec 64} {n : Nat} (hr : 1 ≤ r)
    (hb : (B.regions g')[r]? = some (b, n)) :
    (r ∉ B.born ∧ 0 < n ∧ ∃ i, 32 * i + n ≤ 32 * xs.length ∧ b = el (reg m0 .rdi) i) ∨
      (r ∈ B.born ∧ (r = 3 ∧ n = sz ∧ b = lc m0 + BitVec.ofNat 64 64 ∨
        r = 4 ∧ n = sz ∧ b = lc m0 + BitVec.ofNat 64 (64 + 32 * hl xs) ∨
        r = 5 ∧ L ∧ n = 64 ∧ b = lc m0 + BitVec.ofNat 64 0)) := by
  obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
  rw [hrs] at hp
  rw [hborn]
  rcases (by omega : r ≤ 4 ∨ 5 ≤ r) with h4 | h5
  · rcases r with _ | _ | _ | _ | _ | r
    · omega
    · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact .inl ⟨by cases L <;> decide, by omega, 0, by omega, by rw [g5]; exact (el0 _).symm⟩
    · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact .inl ⟨by cases L <;> decide, by omega, hl xs, by omega, g19⟩
    · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact .inr ⟨by simp, .inl ⟨rfl, rfl, by rw [g20, sp_lc]⟩⟩
    · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact .inr ⟨by simp, .inr (.inl ⟨rfl, rfl, by rw [g21, el_sp]⟩)⟩
    · omega
  · rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at hp
    simp only [List.length_cons, List.length_nil] at hp
    cases L
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getElem?_map] at hp
      cases hj : gs[r - 5]? with
      | none => rw [hj] at hp; cases hp
      | some j =>
        rw [hj, Option.map_some, Option.some.injEq] at hp
        subst hp
        obtain ⟨i, hi, e⟩ := hgs j (List.mem_of_getElem? hj)
        exact .inl ⟨(by simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false]; omega), (by simp), i, (by simp; omega), e⟩
    · rcases (by omega : r = 5 ∨ 6 ≤ r) with rfl | h6
      · simp only [↓reduceIte, Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        exact .inr ⟨by simp, .inr (.inr ⟨rfl, rfl, rfl, by rw [g18 rfl]; exact (BitVec.add_zero _).symm⟩)⟩
      · simp only [↓reduceIte, List.cons_append, List.nil_append] at hp
        rw [show r - 5 = (r - 6) + 1 by omega, List.getElem?_cons_succ, List.getElem?_map] at hp
        cases hj : gs[r - 6]? with
        | none => rw [hj] at hp; cases hp
        | some j =>
          rw [hj, Option.map_some, Option.some.injEq] at hp
          subst hp
          obtain ⟨i, hi, e⟩ := hgs j (List.mem_of_getElem? hj)
          exact .inl ⟨(by simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega),
            (by simp), i, (by simp; omega), e⟩

/-- **A presort cut's regions are new.** -/
theorem s_fresh (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {sz : Nat} {L : Bool} {gs : List Nat} (hrs : B.rs = rsS sz L gs)
    (hborn : B.born = [3, 4] ++ (if L then [5] else []))
    (hro : B.ro = [1, 2] ++ List.range' (5 + if L then 1 else 0) gs.length) (hsz : 32 ≤ sz) (hsz1 : sz ≤ 128)
    (hsz2 : sz ≤ 32 * hl xs) (hn : 32 * hl xs + sz ≤ 32 * xs.length) (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48)
    (g5 : g' 5 = reg m0 .rdi) (g18 : L → g' 18 = lc m0) (g19 : g' 19 = el (reg m0 .rdi) (hl xs))
    (g20 : g' 20 = sp m0) (g21 : g' 21 = el (sp m0) (hl xs))
    (hgs : ∀ j ∈ gs, ∃ i < xs.length, g' j = el (reg m0 .rdi) i) :
    Fresh2 m0 d (Out S 48 m0) B g' 1 := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hw := fun {r b n} => s_where (r := r) (b := b) (n := n) hrs hborn hsz hn g5 g18 g19 g20 g21 hgs
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro' hbb => ?_)
  · rcases hw hr hb with ⟨hnb, hn0, i, hi, rfl⟩ | ⟨hb', h⟩
    · exact ⟨hn0, fun _ => ⟨i, hi, rfl⟩, fun h => absurd h hnb⟩
    · refine ⟨by rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> omega, fun h => absurd hb' h,
        fun _ => ?_⟩
      rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · exact ⟨64, by omega, rfl⟩
      · exact ⟨64 + 32 * hl xs, by omega, rfl⟩
      · exact ⟨0, by omega, rfl⟩
  · rcases hw hr hb with ⟨hnb, -⟩ | ⟨hb1, h1⟩ <;> rcases hw hr2 hb2 with ⟨hnb2, -⟩ | ⟨hb2', h2⟩
    · -- neither born: both read-only
      have k1 : r ∈ B.ro := by
        have := regions_lt (B := B.toCut) hb
        rw [show B.toCut.rs = B.rs from rfl, hrs] at this
        rw [hborn] at hnb
        rw [hro]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at this
        cases L <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.append_nil,
          List.length_cons, List.length_nil, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_range'_1, Nat.add_zero] at hnb this ⊢ <;> omega
      have k2 : r2 ∈ B.ro := by
        have := regions_lt (B := B.toCut) hb2
        rw [show B.toCut.rs = B.rs from rfl, hrs] at this
        rw [hborn] at hnb2
        rw [hro]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at this
        cases L <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.append_nil,
          List.length_cons, List.length_nil, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_range'_1, Nat.add_zero] at hnb2 this ⊢ <;> omega
      exact (hro'.elim (· k1) (· k2)).elim
    · exact absurd (hbb.2 hb2') hnb
    · exact absurd (hbb.1 hb1) hnb2
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ <;>
        first | exact absurd rfl hne | exact lc_apart (by omega) (by omega) (by omega) (by omega)

/-- The ghosts after the entry's edge to a presort cut. -/
abbrev gE (k : Nat) (m0 : MachineData) : Nat → BitVec 64 := gOf σS (entry.envAt k (g0 m0 48) m0)

/-- Their values: `n`, `v`, the frame's base, the locals, `v[h]`, the scratch, the scratch's `[h]`. -/
theorem gE_eq (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) :
    gE k m0 4 = BitVec.ofNat 64 xs.length ∧ gE k m0 5 = reg m0 .rdi ∧
      gE k m0 17 = rspOf m0 - BitVec.ofNat 64 48 ∧ gE k m0 18 = lc m0 ∧ gE k m0 19 = el (reg m0 .rdi) (hl xs) ∧
      gE k m0 20 = sp m0 ∧ gE k m0 21 = el (sp m0) (hl xs) := by
  have hA := entry_at' (k := k) hpre hSt
  have hlb := len_bound hpre
  have e4 : g0 m0 48 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have e5 : g0 m0 48 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hE0 : (entry.envAt k (g0 m0 48) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    show some (g0 m0 48 17, 56) = _; rw [g0_17]
  exact ⟨e4, e5, g0_17, ev_spS hE0, ev_vH e5 e4 (by omega), ev_sc hE0, ev_spH64 hE0 e4 (by omega)⟩

/-- **From the entry to a presort cut**: at `s2` or `s8`, `v[0..)` and `v[h..)` (regions 1, 2) the slice's, the
scratch's `[0..)` and `[h..)` (regions 3, 4) and, at `s2`, the locals (region 5) born on the stack below the frame. -/
theorem to_s (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {st' : MachineState} {Sy : SState} (hm : Match (entry.envAt k (g0 m0 48) m0) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σS entry B 1 Sy limF = true) {sz : Nat} {L : Bool}
    (hrs : B.rs = rsS sz L []) (hborn : B.born = [3, 4] ++ (if L then [5] else [])) (hro : B.ro = [1, 2])
    (hd : B.dirty = frD) (hsz : 32 ≤ sz) (hsz1 : sz ≤ 128) (hn : 32 * hl xs + sz ≤ 32 * xs.length)
    (hsz2 : sz ≤ 32 * hl xs)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gE k m0) st'.data) =
      (B.envAt k (gE k m0) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gE k m0) st'.data)).toNat < q.2)
    (hP : P (gE k m0) st'.data) :
    AtP k S xs m0 B P (gE k m0) st' := by
  have hA := entry_at' (k := k) hpre hSt
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, g5, g17, g18, g19, g20, g21⟩ := gE_eq (k := k) hpre hSt
  have hE0 : (entry.envAt k (g0 m0 48) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    show some (g0 m0 48 17, 56) = _; rw [g0_17]
  have h0 : (B.envAt k (gE k m0) st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [(regs_s (rest := _) hrs).1, g17]
  refine hA.next hm hpc hok (s_fresh hpre hSt hk hrs hborn (by rw [hro]; rfl) hsz hsz1 hsz2 hn g17 g5
      (fun _ => g18) g19 g20 g21 (fun _ h => by cases h)) hal hbd (fun a h => h.elim (fun h => .inl ?_) .inr) hP
  rw [hd]
  rcases inLim_append.mp h with h | h <;> exact frD_move hE0 h0 h

end

/-! ## The presort cuts' aliases -/

section
variable [Kraken.Labels] {E : Env} {m0 : MachineData} {n : Nat}

/-- The locals' and the scratch's words: RSP plus a literal, region `r` at `lc + o`. -/
theorem al_spWords (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {o m r o' : Nat}
    (hb : E.base r + BitVec.ofNat 64 o' = lc m0 + BitVec.ofNat 64 o) :
    ∀ q ∈ spWords o m r o', q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [spWords, List.mem_map, List.mem_range] at hq
  obtain ⟨j, -, rfl⟩ := hq
  show E.base 0 + BitVec.ofInt 64 (-1608 + ((o + 8 * j : Nat) : Int)) = E.base r + _
  rw [Env.base_eq h0, BitVec.ofInt_add, ← BitVec.add_assoc, lc_eq, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    ← addr_add, ← addr_add (E.base r), hb]

omit [Kraken.Labels] in
/-- `l + 32 j`, as the scratch's `[j]` less `64`. -/
theorem sp64 (l : BitVec 64) (j : Nat) :
    l + BitVec.ofNat 64 (32 * j) = l + BitVec.ofNat 64 (64 + 32 * j) + BitVec.ofInt 64 (-64) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (32 * j)),
    ← BitVec.add_assoc (BitVec.ofNat 64 64), show BitVec.ofNat 64 64 + BitVec.ofInt 64 (-64) = 0#64 from rfl,
    BitVec.zero_add]

/-- The presort's aliases, `alP`. -/
theorem al_P (k : Nat) (hn : n < 2 ^ 64) (h4 : E.vars 4 = BitVec.ofNat 64 n) (h5 : E.vars 5 = reg m0 .rdi)
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) (hb1 : E.base 1 = reg m0 .rdi)
    (hb2 : E.base 2 = el (reg m0 .rdi) (n / 2)) (hb3 : E.base 3 = sp m0) (hb4 : E.base 4 = el (sp m0) (n / 2)) :
    ∀ q ∈ alP k, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [alP, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with (rfl | rfl | rfl) | hq
  · show E.vars 5 = _; rw [h5, hb1, z0]
  · rw [ev_vH h5 h4 hn, hb2, z0]
  · exact (ev_spH h0 h4 hn).trans ((sp64 _ _).trans (by rw [hb4, el_sp]))
  · exact al_spWords h0 (o' := 0) (by rw [hb3, sp_lc]; exact BitVec.add_zero _) q hq

/-- The locals' aliases at region `r`. -/
theorem al_loc (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {r : Nat}
    (hb : E.base r = lc m0) : ∀ q ∈ spWords 0 64 r, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 :=
  al_spWords h0 (o' := 0) (by rw [hb])

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- A presort cut's environment: `n`, `v`, the frame, the four groups' bases. -/
theorem env_s {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {sz : Nat} {rest : List (Nat × Nat)}
    (hrs : B.rs = [fr, (5, sz), (19, sz), (20, sz), (21, sz)] ++ rest) (g4 : g' 4 = BitVec.ofNat 64 xs.length)
    (g5 : g' 5 = reg m0 .rdi) (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48) (g19 : g' 19 = el (reg m0 .rdi) (hl xs))
    (g20 : g' 20 = sp m0) (g21 : g' 21 = el (sp m0) (hl xs)) :
    (B.envAt k g' d).vars 4 = BitVec.ofNat 64 xs.length ∧ (B.envAt k g' d).vars 5 = reg m0 .rdi ∧
      (B.envAt k g' d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) ∧
      (B.envAt k g' d).base 1 = reg m0 .rdi ∧ (B.envAt k g' d).base 2 = el (reg m0 .rdi) (hl xs) ∧
      (B.envAt k g' d).base 3 = sp m0 ∧ (B.envAt k g' d).base 4 = el (sp m0) (hl xs) ∧
      (B.envAt k g' d).regions[1]? = some (el (reg m0 .rdi) 0, sz) ∧
      (B.envAt k g' d).regions[2]? = some (el (reg m0 .rdi) (hl xs), sz) ∧
      (B.envAt k g' d).regions[3]? = some (sp m0, sz) ∧
      (B.envAt k g' d).regions[4]? = some (el (sp m0) (hl xs), sz) := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := regs_s (k := k) (g' := g') (d := d) hrs
  exact ⟨g4, g5, by rw [r0, g17], (Env.base_eq r1).trans g5, (Env.base_eq r2).trans g19,
    (Env.base_eq r3).trans g20, (Env.base_eq r4).trans g21, by rw [r1, g5, el0], by rw [r2, g19], by rw [r3, g20],
    by rw [r4, g21]⟩

/-- **From the entry**: the return below `2` elements; else `s2` or `s8`. -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) :
    Eventually (step1 Host.exe) (fun st => DoneP rt S σ xs m0 st ∨ (∃ g, AtP k S xs m0 s2 (PS2 rt σ xs m0) g st) ∨
      ∃ g, AtP k S xs m0 s8 (PS8 rt σ xs m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at' (k := k) hpre hSt
  have hlb := len_bound hpre
  have e4 : g0 m0 48 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have hn : (g0 m0 48 4).toNat = xs.length := by rw [e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : (SBool.cmp .ult .W64 (.var 4) (.lit 2)).eval (entry.envAt k (g0 m0 48) m0) = true := hc.1
    simp only [ev_ult, ev_var, ev_lit, Coarsen.envAt_vars, hn, decide_eq_true_eq] at hc1
    obtain ⟨e1, e2, e3, e5⟩ := hA.exit hm hpc okEntryRet0
    obtain ⟨⟨hdf, hinv⟩, hv⟩ := base_leaf hpre hSt hA rfl hA.p hpre.1.1.2.1 hpre.1.2.1 hm (ww_exit okEntryRet0)
    refine .done _ (.inl (.inl ⟨e1, e2, post_of hpre.1 (show 48 ≤ S by omega) hA rfl rfl (lim := [])
      (fun a h => absurd h noLim0) e3 hdf (hA.kept.trans (hm.kept_ro hA.wf))
      (e5.mono fun a h => h.imp_left fun h => inLim_append.mpr (.inl ((inLim_append.mp h).elim id id))) hinv hv
      (List.Perm.refl _) (pairwise_short (by change xs.length < 2 at hc1; exact hc1))⟩))
  · have hc1 : (SBool.cmp .ult .W64 (.var 4) (.lit 8)).eval (entry.envAt k (g0 m0 48) m0) = true := hc.1
    have hc2 : (SBool.cmp .ult .W64 (.var 4) (.lit 2)).eval (entry.envAt k (g0 m0 48) m0) = false := hc.2.1
    simp only [ev_ult, ev_var, ev_lit, Coarsen.envAt_vars, hn, decide_eq_true_eq, decide_eq_false_iff_not] at hc1 hc2
    rw [show (BitVec.ofNat 64 8).toNat = 8 from rfl] at hc1
    rw [show (BitVec.ofNat 64 2).toNat = 2 from rfl] at hc2
    obtain ⟨hb, hv⟩ := base_leaf hpre hSt hA rfl hA.p hpre.1.1.2.1 hpre.1.2.1 hm (ww_edge okEntryS2)
    obtain ⟨g4, g5, g17, g18, g19, g20, g21⟩ := gE_eq (k := k) hpre hSt
    obtain ⟨h4, h5, h0, hb1, hb2, hb3, hb4, -, -, -, -⟩ :=
      env_s (k := k) (d := st'.data) (B := s2) (rest := [(18, 64)]) rfl g4 g5 g17 g19 g20 g21
    have hr5 : (s2.envAt k (gE k m0) st'.data).regions[5]? = some (lc m0, 64) := by
      have h : (s2.envAt k (gE k m0) st'.data).regions[5]? = (s2.rs[5]?).map fun (p : Nat × Nat) =>
        (gE k m0 p.1, p.2) :=
        Cut.regions_get s2.toCut _ 5
      rw [h]; show some (gE k m0 18, 64) = _; rw [g18]
    refine .done _ (.inr (.inl ⟨_, to_s hpre hSt hm hpc okEntryS2 (L := true) rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (fun q hq => ?_) (fun q hq => by simp [s2] at hq) ⟨hb, hv, by omega, hc1⟩⟩))
    simp only [s2, List.mem_append] at hq
    rcases hq with hq | hq
    · exact al_P 1 (by omega) h4 h5 h0 hb1 hb2 hb3 hb4 q hq
    · exact al_loc h0 (Env.base_eq hr5) q hq
  · have hc1 : (SBool.cmp .ult .W64 (.var 4) (.lit 8)).eval (entry.envAt k (g0 m0 48) m0) = false := hc.1
    simp only [ev_ult, ev_var, ev_lit, Coarsen.envAt_vars, hn, decide_eq_false_iff_not] at hc1
    rw [show (BitVec.ofNat 64 8).toNat = 8 from rfl] at hc1
    obtain ⟨hb, hv⟩ := base_leaf hpre hSt hA rfl hA.p hpre.1.1.2.1 hpre.1.2.1 hm (ww_edge okEntryS8)
    obtain ⟨g4, g5, g17, -, g19, g20, g21⟩ := gE_eq (k := k) hpre hSt
    obtain ⟨h4, h5, h0, hb1, hb2, hb3, hb4, -, -, -, -⟩ :=
      env_s (k := k) (d := st'.data) (B := s8) (rest := []) rfl g4 g5 g17 g19 g20 g21
    exact .done _ (.inr (.inr ⟨_, to_s hpre hSt hm hpc okEntryS8 (L := false) rfl rfl rfl rfl (by decide)
      (by decide) (by omega) (by omega) (al_P 4 (by omega) h4 h5 h0 hb1 hb2 hb3 hb4)
      (fun q hq => by
        simp only [s8, List.mem_append] at hq
        rcases hq with hq | hq <;> exact bdG_ok _ _ q hq) ⟨hb, hv, by omega⟩⟩))

end

end

end ProverAsm.Bus.X64.Sort.SmallE
