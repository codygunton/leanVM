module

public import ProverAsm.Commit.X64.Rows.RbPlacesRun
public import ProverAsm.Commit.X64.Rows.PlacesEntry

/-!
# `additive_ntt_f64::rows`, tag 2: the places (756 to 1815)

`places_filled`: from 756, where the walk starts again, the code captures its locals, allocates the places and fills
them, or the allocation fails.
-/

namespace ProverAsm.Commit.X64.Rows.Tag2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- The cut after the `malloc`, without the alias of the stack argument. -/
def pm0 : Cut2 := { pm with aliases := [] }

/-- The ghosts at 756. -/
def fixZ (N deep n : Nat) (X : Old) (cnt : Nat) : List (Nat × BitVec 64) :=
  [(21, BitVec.ofNat 64 cnt), (22, BitVec.ofNat 64 n), (23, BitVec.ofNat 64 (N - deep)),
    (25, BitVec.ofNat 64 deep), (60, BitVec.ofNat 64 (N - deep)), (36, BitVec.ofNat 64 N),
    (56, BitVec.ofNat 64 (n * 2 ^ (N - deep))), (55, BitVec.ofNat 64 X.tot), (24, X.sub), (54, X.built), (34, X.it)]

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {X : Old} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

sym_walk wZ := run code jtP cutsP zA.i zA.S

/-- **From 756 to the `malloc` of the places.** -/
theorem z_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW1 : ArmPre rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) zA (Allocd rt σ0 m0 [] [] (fixZ N deep n X ps.length)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pm0
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixB N deep n X ps.length) 24 (8 * ps.length)) g st
      (rtRel σ0.own)) st := by
  have hS : 608 ≤ S := by omega
  have hC := hW1.ctx hS
  have hc : Std1 zA = true := by decide +kernel
  have hstd := std7 hW1 hS hA hc rfl
  have hcl := hW1.cnt_lt
  have hp0 := hW1.ps0
  have f := hA.p.2.2.1
  have h20 : g 20 = off (rspOf m0) 8 :=
    congrArg Prod.fst (Option.some.inj (show some (g 20, 8) = some (off (rspOf m0) 8, 8) from
      region1_eq hA hc (i := 6) (by decide)))
  have f21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixZ])
  refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wZ ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h : g 21 = 0 := (zero_test (.var 21) hc1.1).mp rfl
    rw [f21] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have hdi : (reg st1.data .rdi).toNat = 8 * ps.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .mul .W64 (.var 21) (.lit 8)) rfl,
        mul_ev (env := zA.envAt k g st.data) (a := .var 21) (n := 8) f21 rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mul_comm]
    refine Eventually.mono (malloc_call_of_rt (fun _ h => h) (fun _ h => .inl (.inl h)) (fun _ h => .inl h)
      (B := pm0) hC hSr hmal hA hstd (by decide +kernel) (by decide) hm hpc rfl rfl hdi
      (σs := [(26, .var 60), (37, .var 56), (70, .var 24), (71, .var 54), (72, .var 55), (73, .var 34)]) (j := 24) (p := 7) (lim := [(0, 0, 608)])
      (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide)
      (fix' := (20, off (rspOf m0) 8) :: fixB N deep n X ps.length) (fun p hp d => ?_) (by omega)
      (ProverAsm.Runtime.CallRule.of hW1.al hW1.df))
      fun st2 h => ⟨_, h⟩
    simp only [fixB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h20
    · exact f21
    · exact f (22, _) (by simp [fixZ])
    · exact f (23, _) (by simp [fixZ])
    · exact f (25, _) (by simp [fixZ])
    · exact f (60, _) (by simp [fixZ])
    · exact f (36, _) (by simp [fixZ])
    · exact f (56, _) (by simp [fixZ])
    · exact f (24, _) (by simp [fixZ])
    · exact f (54, _) (by simp [fixZ])
    · exact f (55, _) (by simp [fixZ])
    · exact f (34, _) (by simp [fixZ])

sym_walk wPm := run code jtP cutsP pm.i pm.S

/-- **From the `malloc` of the places to 1815**: a null block ends at `handle_error`; else the loops fill it. -/
theorem pm_step (hp : Placed code k) (hW1 : ArmPre rt S σ0 N n ps xs w m0) (hN : N ≤ 63) (hS : 608 ≤ S)
    (hA0 : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pm0
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixB N deep n X ps.length) 24 (8 * ps.length)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ Filled1 k rt S σ0 m0 N deep n X ps st') st := by
  have hC := hW1.ctx hS
  have hsz := hW1.size
  have hn0 := hW1.n0
  have hcl : ps.length < 2 ^ 60 := by
    have : 1 * ps.length ≤ n * ps.length := Nat.mul_le_mul_right _ hn0
    omega
  have hp0 := hW1.ps0
  obtain ⟨g, hA⟩ : ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pm
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixB N deep n X ps.length) 24 (8 * ps.length)) g st
      (rtRel σ0.own) := by
    refine ⟨_, hA0.next (B := pm) hA0.m hA0.pc (σ := []) (p := 7) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr) hA0.p⟩
    obtain rfl := List.mem_singleton.mp hq
    show g 17 + BitVec.ofInt 64 616 = g 20 + BitVec.ofInt 64 0
    rw [base17 hA0, hA0.p.2.2.1 (20, off (rspOf m0) 8) List.mem_cons_self,
      show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
    exact (BitVec.add_zero _).symm
  have hc : Std1 pm = true := by decide +kernel
  have hstd := std7 hW1 hS hA hc rfl
  obtain ⟨hdf, -, f', σ, hrt, -, hcase⟩ := hA.p
  have f : ∀ p ∈ fixB N deep n X ps.length, g p.1 = p.2 := fun p hp => f' p (List.mem_cons_of_mem _ hp)
  have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixB])
  have h26 : g 26 = BitVec.ofNat 64 (N - deep) := f (26, BitVec.ofNat 64 (N - deep)) (by simp [fixB])
  have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
  have e21 : (Sym.var 21).eval (pm.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
  have hmk : (Sym.bin .shl .W64 (.lit 18446744073709551615) (.var 26)).eval (pm.envAt k g st.data) =
      maskN (N - deep) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (g 26) = _
    rw [h26, maskN]
  -- the block, at the head of a loop
  have hpl : g 24 ≠ 0 → ∀ {Sy : SState} {st1 : MachineState}, Match (pm.envAt k g st.data) Sy st1.data →
      writesWithin Sy [] = true → PlacesAt rt σ0 m0 ps (N - deep) 0 (g 24) st1.data := fun h0 Sy st1 hm hw => by
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    exact ⟨⟨h0, h8, σ, rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt
      fun r hr b z hb => (no8 rfl (by omega) hb).elim, hl, hnb.kept (hm.kept_ro hA.wf)⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hnz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)).eval (pm.envAt k g st.data) = false →
      g 24 ≠ 0 := fun h h0 => by
    have := (zero_test (.var 24) h).mpr h0
    cases this
  have hno : ∀ r, 8 ≤ r → ∀ b z, (pm.regions g)[r]? = some (b, z) →
      ∀ j < z, σ0.own (b + BitVec.ofNat 64 j) ∨ Unm m0 (b + BitVec.ofNat 64 j) :=
    fun r hr b z hb => (no8 rfl (by omega) hb).elim
  refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wPm ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
    fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.of_raw hpc.1 (by
      rw [show reg st1.data .rdi = 8#64 from hm.regs .rdi (.lit 8) rfl]
      decide) (ProverAsm.Runtime.cause_of_null hcase ((zero_test (.var 24) hc.1).mp rfl))))
  · have h16 : (!(SBool.cmp .ult .W64 (.var 21) (.lit 16)).eval (pm.envAt k g st.data)) = true := ht.1
    rw [ult_ev (n := 16) e21 rfl (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h16
    have hok : edgeOk2 [(27, .bin .shl .W64 (.lit 18446744073709551615) (.var 26)), (28, .lit 0),
        (29, .bin .and .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 18446744073709551488)),
        (30, .bin .and .W64 (.lit 1152921504606846960) (.var 21)),
        (31, .un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.var 26))), (32, .var 9), (33, .var 24)]
        pm p16 7 wPm.S1 [] = true := by decide +kernel
    have hpl1 := hpl (hnz ht.2.2.1) hm (edgeOk2_within hok)
    have hT : TurnAt m0 ps.length 16 0 (gOf [(27, .bin .shl .W64 (.lit 18446744073709551615) (.var 26)), (28, .lit 0),
        (29, .bin .and .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 18446744073709551488)),
        (30, .bin .and .W64 (.lit 1152921504606846960) (.var 21)),
        (31, .un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.var 26))), (32, .var 9), (33, .var 24)]
        (pm.envAt k g st.data)) :=
      ⟨by omega, h9.trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
    refine Eventually.mono (run16 hp hW1 hN hS ((ps.length / 16 * 16 - 16) / 16) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := p16) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT, hmk, ?_, rfl, ?_, ?_⟩))
      fun _ h => .inr h
    · show UnOp.apply .not .W64 ((Sym.bin .shl .W64 (.lit 18446744073709551615) (.var 26)).eval
        (pm.envAt k g st.data)) = _
      rw [hmk]
      simp only [UnOp.apply, low_W64, ext_W64]
    · show BinOp.apply .and .W64 ((Sym.bin .mul .W64 (.var 21) (.lit 8)).eval (pm.envAt k g st.data))
        (BitVec.ofNat 64 18446744073709551488) = _
      rw [mul_ev (env := pm.envAt k g st.data) (n := 8) e21 rfl]
      exact and128 hcl
    · show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846960) (g 21) = _
      rw [h21]
      exact and16 hcl
  · have h4 : (!(SBool.cmp .ult .W64 (.var 21) (.lit 4)).eval (pm.envAt k g st.data)) = true := ht.2.1
    rw [ult_ev (n := 4) e21 rfl (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h4
    have hok : edgeOk2 [(27, .bin .shl .W64 (.lit 18446744073709551615) (.var 26)), (28, .lit 0),
        (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)), (32, .var 9), (33, .var 24)] pm p4 7 wPm.S2 [] =
        true := by decide +kernel
    have hpl1 := hpl (hnz ht.2.2.1) hm (edgeOk2_within hok)
    have hT : TurnAt m0 ps.length 4 0 (gOf [(27, .bin .shl .W64 (.lit 18446744073709551615) (.var 26)), (28, .lit 0),
        (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)), (32, .var 9), (33, .var 24)]
        (pm.envAt k g st.data)) :=
      ⟨by omega, h9.trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
    refine Eventually.mono (run4 hp hW1 hN hS ((ps.length / 4 * 4 - 4) / 4) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := p4) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT, hmk, rfl, ?_⟩))
      fun _ h => .inr h
    show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846972) (g 21) = _
    rw [h21]
    exact and4 hcl
  · have hok : edgeOk2 [(27, .bin .shl .W64 (.lit 18446744073709551615) (.var 26)), (28, .lit 0), (32, .var 9),
        (33, .var 24)] pm p1 7 wPm.S3 [] = true := by decide +kernel
    have hpl1 := hpl (hnz ht.2.1) hm (edgeOk2_within hok)
    have hT : TurnAt m0 ps.length 1 0 (gOf [(27, .bin .shl .W64 (.lit 18446744073709551615) (.var 26)), (28, .lit 0),
        (32, .var 9), (33, .var 24)] (pm.envAt k g st.data)) :=
      ⟨by omega, h9.trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
    exact Eventually.mono (run1 hp hW1 hN hS (ps.length - 1) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := p1) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT, hmk, rfl⟩))
      fun _ h => .inr h

/-- **From 756 to the filled places.** -/
theorem places_filled (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW1 : ArmPre rt S σ0 N n ps xs w m0) (hN : N ≤ 63)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) zA (Allocd rt σ0 m0 [] [] (fixZ N deep n X ps.length)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AllocAbort st ∨ Filled1 k rt S σ0 m0 N deep n X ps st) st :=
  Eventually.bind (z_step hp hmal hSr hW1 hA) fun _ ⟨_, h⟩ => pm_step hp hW1 hN (by omega) h

end

end

#guard_axioms places_filled

end ProverAsm.Commit.X64.Rows.Tag2
