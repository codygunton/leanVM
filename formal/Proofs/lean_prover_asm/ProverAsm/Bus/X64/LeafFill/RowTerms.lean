module

public import ProverAsm.Bus.X64.LeafFill.Rows

/-!
# `LeafBlock::fill`: the terms at one row

- `ut_step`: from the head of the loop over the terms to the accumulation;
- `uk_step`: the source's value times the coefficient added to the unreduced sums; `ut_loop`: all the terms.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (srcVal colAt Source)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The head of the loop over the terms** with any values at the ghosts 200 to 203, which the cut does not name. -/
theorem ut_set (hx : Ok x) {j i : Nat} (hA : At k x bf ut (UtQ x j i) g st) (v : Nat → BitVec 64) :
    ∃ g', At k x bf ut (UtQ x j i) g' st ∧ ∀ n < 4, g' (200 + n) = v n := by
  have one : ∀ {g : Nat → BitVec 64} (n : Nat) (w : BitVec 64), n < 4 → At k x bf ut (UtQ x j i) g st →
      At k x bf ut (UtQ x j i) (setG g (200 + n) w) st := fun {g} n w hi h ↦ by
    have hne : ∀ j < 200, setG g (200 + n) w j = g j := fun j hj ↦ setG_ne (by omega)
    refine h.update (by omega) (fun p hp ↦ ?_) (by interval_cases n <;> decide +kernel) ?_
    · have : ut.rs.all (fun p ↦ decide (p.1 < 200)) = true := by decide
      have := List.all_eq_true.mp this p hp
      rw [decide_eq_true_eq] at this
      omega
    · obtain ⟨-, hL, hS, hi', h157, h158⟩ := h.p
      exact ⟨hL.move hx (fun m hm ↦ hne m (by
          simp only [rKept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm; omega)) ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩,
        hS.move fun m _ h2 ↦ hne m (by omega), hi', (hne 157 (by decide)).trans h157, (hne 158 (by decide)).trans h158⟩
  have h := one 3 (v 3) (by decide) (one 2 (v 2) (by decide) (one 1 (v 1) (by decide) (one 0 (v 0) (by decide) hA)))
  refine ⟨_, h, fun n hn ↦ ?_⟩
  interval_cases n <;> simp [setG]

/-- The term's coefficient, loaded. -/
theorem uco_of (hx : Ok x) {j i : Nat} (hA : At k x bf ut (UtQ x j i) g st) {G : Nat → BitVec 64}
    (h : ∀ c < 3, G (170 + c) = (Sym.load 9 (24 + 8 * c) 8).eval (ut.envAt k g st.data)) : UCo x i G := fun c hc ↦ by
  obtain ⟨-, -, -, hi, -, h158⟩ := hA.p
  rw [h c hc]
  have hT := (term_at hx hA (by decide) (by decide) hi).2
  refine load_lm (by rw [env_reg (A := ut) (r := 9) (j := 158) (n := 48) rfl, h158]) (o' := 24) rfl hc ?_ hT
  rw [add_ofNat]
  exact (inK_tm hx (o := 48 * i + 24) (len := 24) (by omega) (by decide)).1

/-- A column's first word in the entry's region. -/
theorem ent_word (hx : Ok x) {c : Nat} (hc : c < x.cols.length) {env : Env} {r n : Nat} (hr : env.regions[r]? = some (x.ent c, n))
    (hd : ∀ a, x.inputs a → env.mem0.get? a = x.m0.dmem.get? a) : (Sym.load r 0 8).eval env = BitVec.ofNat 64 (x.cs.getD c 0).toNat :=
  load_nat hr (by rw [show x.ent c + BitVec.ofNat 64 0 = x.ent c from BitVec.add_zero _]; exact (col_entry hx hc hd).1)

/-- **A term**: from the head of the loop over the terms to the accumulation. -/
theorem ut_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {j i : Nat} (hA0 : At k x bf ut (UtQ x j i) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf uk (UkQ x j i) g' st') st := by
  let i1 := match (x.tm i).1 with | .col c => c | .prod c _ => c | .index => 0
  let i2 := match (x.tm i).1 with | .col _ => 0 | .prod _ c => c | .index => 0
  obtain ⟨g, hA, hv⟩ := ut_set hx hA0 fun m ↦ match m with
    | 0 => x.ent i1 | 1 => x.ent i2 | 2 => x.cw i1 (x.zr j) | _ => x.cw i2 (x.zr j)
  have h200 : g 200 = x.ent i1 := hv 0 (by decide)
  have h201 : g 201 = x.ent i2 := hv 1 (by decide)
  have h202 : g 202 = x.cw i1 (x.zr j) := hv 2 (by decide)
  have h203 : g 203 = x.cw i2 (x.zr j) := hv 3 (by decide)
  clear hv hA0
  obtain ⟨-, hL, hS, hi, h157, h158⟩ := hA.p
  have htm := load_term hx hA (by decide) (by decide) (r := 9) (w := 158) (n := 48) rfl h158 hi
  have z0 : ∀ {v : BitVec 64}, (Sym.load 9 0 8).eval (ut.envAt k g st.data) = v → (zeroS (.load 9 0 8)).eval (ut.envAt k g st.data) = decide (v = 0) := fun {v} h ↦ by
    rw [zero_eval v.isLt (h.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))]
    congr 1
    exact propext ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
  have z1 : ∀ {v : BitVec 64}, (Sym.load 9 0 8).eval (ut.envAt k g st.data) = v →
      (SBool.not (.cmp .eq .W64 (.load 9 0 8) (.lit 1))).eval (ut.envAt k g st.data) = decide (v ≠ 1) := fun {v} h ↦ by
    show (!(CmpOp.apply .eq .W64 ((Sym.load 9 0 8).eval (ut.envAt k g st.data)) (BitVec.ofNat 64 1))) = _
    rw [h, eq64, ← decide_not]
    congr 1
    exact propext ⟨fun h e ↦ h (by rw [e]; rfl), fun h e ↦ h (BitVec.eq_of_toNat_eq e)⟩
  have h159 : (Sym.ptr 9 0).eval (ut.envAt k g st.data) = x.tp + BitVec.ofNat 64 (48 * i) := by
    show (ut.envAt k g st.data).base 9 + BitVec.ofInt 64 0 = _
    rw [env_base (A := ut) (r := 9) (j := 158) (n := 48) rfl, h158]
    exact BitVec.add_zero _
  have hro := hL.rows hx
  refine hA.walk hr hp hx wUt ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · -- a column
    have hc := holds_cond h (c := zeroS (.load 9 0 8)) (b := true) (by decide +kernel)
    have hsrc : ∃ c, (x.tm i).1 = .col c := by
      revert htm
      cases (x.tm i).1 with
      | col c => exact fun _ ↦ ⟨c, rfl⟩
      | prod c c' => intro h; rw [z0 h.1] at hc; cases hc
      | index => intro h; rw [z0 h] at hc; cases hc
    obtain ⟨c, hsrc⟩ := hsrc
    have hi1 : i1 = c := by show (match (x.tm i).1 with | .col c => c | .prod c _ => c | .index => 0) = c; rw [hsrc]
    rw [hi1] at h200 h202
    rw [hsrc] at htm
    obtain ⟨hcl, hlen, -⟩ := col_of1 hx hL hi (c := c) (by rw [hsrc]; exact List.mem_singleton_self _)
    have hSm := same_of hA h.1 (eOk_parts eUtC).1 (by decide)
    let G := gOf sUtC (ut.envAt k g st.data)
    have hL' : RG x j G st'.data := hL.move hx (gOf_keep (by decide)) hSm
    have h86 : G 86 = BitVec.ofNat 64 c := htm.2
    have h88 : G 88 = x.ent c := h200
    have h140 : G 140 = x.cw c (x.zr j) := h202
    have hk := col_kinds hx hcl (z := x.zr j) (m := 1) hlen (by decide)
    refine uc_step hr hp hx (c := c) (edgeF (B := uc) (Q' := UcQ x j i c) hx hA h.1 h.2.2 eUtC (l := [(155, 24), (88, 16), (140, 8)]) rfl (by decide)
      (fun r q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq) fun _ ↦
      ⟨hL', hS.move fun m h1 h2 ↦ gOf_none fun q hq he ↦ ?_, hi, h157, uco_of hx hA fun c hc ↦ by interval_cases c <;> rfl, h159, hsrc, h86, h88, h140⟩)
    · rcases r with _ | _ | _ | r
      · cases hq
        exact ⟨hL'.out1 hx, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (G 88) 16; rw [h88]; exact hk.1, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (G 140) 8; rw [h140]; exact hk.2, fun h ↦ by cases h⟩
      · cases hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · show (entS (.var 86)).eval (uc.envAt k G st'.data) = (uc.envAt k G st'.data).base 9 + BitVec.ofInt 64 0
        rw [env_base (A := uc) (r := 9) (j := 88) (n := 16) rfl, h88, ent_eval (env := uc.envAt k G st'.data) (v := .var 86) (i := c) hL'.g8 h86]
        exact (BitVec.add_zero _).symm
      · obtain rfl := List.mem_singleton.mp hq
        show (colS 9 157).eval (uc.envAt k G st'.data) = (uc.envAt k G st'.data).base 10 + BitVec.ofInt 64 0
        rw [env_base (A := uc) (r := 10) (j := 140) (n := 8) rfl, h140, colS_eval (env := uc.envAt k G st'.data) (w := 157) (i := c) (z := x.zr j)
          (ent_word hx hcl (by rw [env_reg (A := uc) (r := 9) (j := 88) (n := 16) rfl, h88]) hL'.inp) h157]
        exact (BitVec.add_zero _).symm
    · have : sUtC.all (fun q ↦ decide (q.1 < 160 ∨ 166 ≤ q.1)) = true := by decide
      have := List.all_eq_true.mp this q hq
      rw [decide_eq_true_eq] at this; omega
  · -- the index
    have hc := holds_cond h (c := zeroS (.load 9 0 8)) (b := false) (by decide +kernel)
    have hc' := holds_cond h (c := .not (.cmp .eq .W64 (.load 9 0 8) (.lit 1))) (b := true) (by decide +kernel)
    have hsrc : (x.tm i).1 = .index := by
      revert htm
      cases (x.tm i).1 with
      | col c => intro h; rw [z0 h.1] at hc; cases hc
      | prod c c' => intro h; rw [z1 h.1] at hc'; cases hc'
      | index => exact fun _ ↦ rfl
    have hSm := same_of hA h.1 (eOk_parts eUtK).1 (by decide)
    refine .done _ ⟨gOf sUtK (ut.envAt k g st.data), edgeF (B := uk) (Q' := UkQ x j i) hx hA h.1 h.2.2 eUtK (l := [(155, 24)]) rfl (by decide)
      (out_reg1 hx hL rfl) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun _ ↦ ⟨hL.move hx (gOf_keep (by decide)) hSm,
        hS.move fun m h1 h2 ↦ gOf_none fun q hq he ↦ ?_, hi, h157, uco_of hx hA fun c hc ↦ by interval_cases c <;> rfl, h159, ?_⟩⟩
    · have : sUtK.all (fun q ↦ decide (q.1 < 160 ∨ 166 ≤ q.1)) = true := by decide
      have := List.all_eq_true.mp this q hq
      rw [decide_eq_true_eq] at this; omega
    · show g 152 = _
      rw [hL.g152]
      unfold Ctx.tv
      rw [hsrc]
      exact (gw _).symm
  · -- a product
    have hc := holds_cond h (c := zeroS (.load 9 0 8)) (b := false) (by decide +kernel)
    have hc' := holds_cond h (c := .not (.cmp .eq .W64 (.load 9 0 8) (.lit 1))) (b := false) (by decide +kernel)
    have hsrc : ∃ c c', (x.tm i).1 = .prod c c' := by
      revert htm
      cases (x.tm i).1 with
      | col c => intro h; rw [z0 h.1] at hc; cases hc
      | prod c c' => exact fun _ ↦ ⟨c, c', rfl⟩
      | index => intro h; rw [z1 h] at hc'; cases hc'
    obtain ⟨c, c', hsrc⟩ := hsrc
    have hi1 : i1 = c := by show (match (x.tm i).1 with | .col c => c | .prod c _ => c | .index => 0) = c; rw [hsrc]
    have hi2 : i2 = c' := by show (match (x.tm i).1 with | .col _ => 0 | .prod _ c => c | .index => 0) = c'; rw [hsrc]
    rw [hi1] at h200 h202
    rw [hi2] at h201 h203
    rw [hsrc] at htm
    obtain ⟨hcl, hlen, -⟩ := col_of1 hx hL hi (c := c) (by rw [hsrc]; exact List.mem_cons_self ..)
    obtain ⟨hcl', hlen', -⟩ := col_of1 hx hL hi (c := c') (by rw [hsrc]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have hSm := same_of hA h.1 (eOk_parts eUtP).1 (by decide)
    let G := gOf sUtP (ut.envAt k g st.data)
    have hL' : RG x j G st'.data := hL.move hx (gOf_keep (by decide)) hSm
    have h158' : G 158 = x.tp + BitVec.ofNat 64 (48 * i) := h158
    have h86 : G 86 = BitVec.ofNat 64 c := htm.2.1
    have h88 : G 88 = x.ent c := h200
    have h89 : G 89 = x.ent c' := h201
    have h140 : G 140 = x.cw c (x.zr j) := h202
    have h141 : G 141 = x.cw c' (x.zr j) := h203
    have hk := col_kinds hx hcl (z := x.zr j) (m := 1) hlen (by decide)
    have hk' := col_kinds hx hcl' (z := x.zr j) (m := 1) hlen' (by decide)
    have ht2 : (Sym.load 9 16 8).eval (up.envAt k G st'.data) = BitVec.ofNat 64 c' := by
      have h0 : TermAt x.m0.dmem (off x.tp (48 * i)) (x.tm i) := by rw [tm_getElem hi]; exact hx.blk.1.2 i hi
      have h2 := h0.1
      rw [hsrc] at h2
      refine load_bytes (b := x.tp + BitVec.ofNat 64 (48 * i)) (by rw [env_reg (A := up) (r := 9) (j := 158) (n := 48) rfl, h158']) fun t ht ↦ ?_
      have := ProverAsm.Bus.X64.LayoutTables.bytes_of_usizeAt h2.2.2 t ht
      unfold off at this
      rw [add_ofNat, add_ofNat] at this
      rw [add_ofNat]
      exact (hL'.inp _ (hx.tmIn (48 * i + (16 + t)) (by omega))).trans this
    refine up_step hr hp hx (c := c) (c' := c') (edgeF (B := up) (Q' := UpQ x j i c c') hx hA h.1 h.2.2 eUtP
      (l := [(155, 24), (158, 48), (88, 16), (89, 16), (140, 8), (141, 8)]) rfl (by decide)
      (fun r q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq) fun _ ↦
      ⟨hL', hS.move fun m h1 h2 ↦ gOf_none fun q hq he ↦ ?_, hi, h157, uco_of hx hA fun c hc ↦ by interval_cases c <;> rfl, h158', hsrc, h86, h88, h89, h140, h141⟩)
    · rcases r with _ | _ | _ | _ | _ | _ | r
      · cases hq
        exact ⟨hL'.out1 hx, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (G 158) 48; rw [h158']; exact inK_tm hx (by omega) (by decide), fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (G 88) 16; rw [h88]; exact hk.1, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (G 89) 16; rw [h89]; exact hk'.1, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (G 140) 8; rw [h140]; exact hk.2, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (G 141) 8; rw [h141]; exact hk'.2, fun h ↦ by cases h⟩
      · cases hq
    · simp only [show up.aliases = [(entS (.var 86), 10, 0), (entS (.load 9 16 8), 11, 0), (colS 10 157, 12, 0), (colS 11 157, 13, 0)] from rfl,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · show (entS (.var 86)).eval (up.envAt k G st'.data) = (up.envAt k G st'.data).base 10 + BitVec.ofInt 64 0
        rw [env_base (A := up) (r := 10) (j := 88) (n := 16) rfl, h88, ent_eval (env := up.envAt k G st'.data) (v := .var 86) (i := c) hL'.g8 h86]
        exact (BitVec.add_zero _).symm
      · show (entS (.load 9 16 8)).eval (up.envAt k G st'.data) = (up.envAt k G st'.data).base 11 + BitVec.ofInt 64 0
        rw [env_base (A := up) (r := 11) (j := 89) (n := 16) rfl, h89, ent_eval (env := up.envAt k G st'.data) (v := .load 9 16 8) (i := c') hL'.g8 ht2]
        exact (BitVec.add_zero _).symm
      · show (colS 10 157).eval (up.envAt k G st'.data) = (up.envAt k G st'.data).base 12 + BitVec.ofInt 64 0
        rw [env_base (A := up) (r := 12) (j := 140) (n := 8) rfl, h140, colS_eval (env := up.envAt k G st'.data) (w := 157) (i := c) (z := x.zr j)
          (ent_word hx hcl (by rw [env_reg (A := up) (r := 10) (j := 88) (n := 16) rfl, h88]) hL'.inp) h157]
        exact (BitVec.add_zero _).symm
      · show (colS 11 157).eval (up.envAt k G st'.data) = (up.envAt k G st'.data).base 13 + BitVec.ofInt 64 0
        rw [env_base (A := up) (r := 13) (j := 141) (n := 8) rfl, h141, colS_eval (env := up.envAt k G st'.data) (w := 157) (i := c') (z := x.zr j)
          (ent_word hx hcl' (by rw [env_reg (A := up) (r := 11) (j := 89) (n := 16) rfl, h89]) hL'.inp) h157]
        exact (BitVec.add_zero _).symm
    · have : sUtP.all (fun q ↦ decide (q.1 < 160 ∨ 166 ≤ q.1)) = true := by decide
      have := List.all_eq_true.mp this q hq
      rw [decide_eq_true_eq] at this; omega

/-- **The accumulation**, then the next term or the reduction. -/
theorem uk_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {j i : Nat} (hA : At k x bf uk (UkQ x j i) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf uv (UvQ x j) g' st' ∨ At k x bf ut (UtQ x j (i + 1)) g' st') st := by
  obtain ⟨-, hL, hS, hi, h157, hC, h159, h173⟩ := hA.p
  have hsum : ∀ {c : Nat}, c < 3 → red ((xo (lo64 (.var (170 + c)) (.var 173)) (.var (160 + 2 * c))).eval (uk.envAt k g st.data))
      ((xo (hi64 (.var (170 + c)) (.var 173)) (.var (161 + 2 * c))).eval (uk.envAt k g st.data)) = lm (x.psum (x.zr j) (i + 1)) c := fun {c} hc ↦ by
    rw [xo_eval, xo_eval, lo64_eval, hi64_eval, red_xor]
    show rp (g (170 + c)) (g 173) ^^^ red (g (160 + 2 * c)) (g (161 + 2 * c)) = _
    rw [hS c hc, hC c hc, h173, psum_succ, lm_add, lm_mulK, BitVec.xor_comm]
  have h48 : BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 159) = x.tp + BitVec.ofNat 64 (48 * (i + 1)) := by
    rw [h159, add64, BitVec.add_comm, add_ofNat]; rfl
  have hc : (SBool.cmp .eq .W64 (add (.lit 48) (.var 159)) (.var 153)).eval (uk.envAt k g st.data) = decide (i + 1 = x.T) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 159)) (g 153) = _
    have h1 : 0 < 48 * (i + 1) := by omega
    have h2 : 48 * (i + 1) ≤ 48 * x.T := by omega
    have h3 : x.tp.toNat + 48 * x.T ≤ 2 ^ 64 := hx.tmNw
    rw [h48, hL.g153, eq64]
    congr 1
    rw [end_iff h1 h2 h3]
    exact propext ⟨fun h ↦ by omega, fun h ↦ by rw [h]⟩
  refine hA.walk hr hp hx wUk ⟨trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := hc.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    refine .done _ ⟨gOf sUacc (uk.envAt k g st.data), .inl (edgeF (B := uv) (Q' := UvQ x j) hx hA h.1 h.2.2 eUkV (l := [(155, 24)]) rfl (by decide)
      (out_reg1 hx hL rfl) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hSm ↦ ⟨hL.move hx (gOf_keep (by decide)) hSm, fun c hc ↦ ?_⟩)⟩
    rw [← h0, ← hsum hc]
    congr 1 <;> (interval_cases c <;> rfl)
  · have h0 := hc.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    have h158 : gOf sUkT (uk.envAt k g st.data) 158 = x.tp + BitVec.ofNat 64 (48 * (i + 1)) := h48
    refine .done _ ⟨gOf sUkT (uk.envAt k g st.data), .inr (edgeF (B := ut) (Q' := UtQ x j (i + 1)) hx hA h.1 h.2.2 eUkT (l := [(155, 24), (158, 48)]) rfl
      (by decide) (fun r q hq ↦ ?_) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hSm ↦ ⟨hL.move hx (gOf_keep (by decide)) hSm, fun c hc ↦ ?_,
        by omega, h157, h158⟩)⟩
    · rcases r with _ | _ | r
      · cases hq
        exact ⟨(show InK x .out (g 155) 24 from hL.out1 hx), fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sUkT (uk.envAt k g st.data) 158) 48; rw [h158]; exact inK_tm hx (by omega) (by decide), fun h ↦ by cases h⟩
      · cases hq
    · rw [← hsum hc]
      congr 1 <;> (interval_cases c <;> rfl)

/-- **All the terms of a row.** -/
theorem ut_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {j n : Nat} : ∀ {i : Nat} {g : Nat → BitVec 64} {st : MachineState}, x.T - i = n →
    At k x bf ut (UtQ x j i) g st → Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf uv (UvQ x j) g' st') st := by
  induction n with
  | zero => intro i g st hn hA; have := hA.p.2.2.2.1; omega
  | succ n ih =>
    intro i g st hn hA
    refine (ut_step hr hp hx hA).bindR fun st1 ⟨g1, h1⟩ ↦ (uk_step hr hp hx h1).bindR fun st2 ⟨g2, h2⟩ ↦ ?_
    rcases h2 with h2 | h2
    · exact .done _ ⟨g2, h2⟩
    · exact ih (by omega) h2

end

end

end ProverAsm.Bus.X64.LeafFill
