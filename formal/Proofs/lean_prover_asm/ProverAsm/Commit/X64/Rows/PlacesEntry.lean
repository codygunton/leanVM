module

public import ProverAsm.Commit.X64.Rows.PlacesRun

/-!
# `rows` of a codeword kept before its deep layers: from the entry to the places

`cap_step` runs from the entry to the `malloc` of the places, and `pm_step` from there to the first of the three loops.
`places_filled` is both, with the loops: at 1174 the captures are on the frame and all the places are filled.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- The entry of the arm for a codeword kept before its deep layers. -/
abbrev arg1 : Cut2 := argR 53

/-- `pm`, as the call of `malloc` gives it. -/
def pm0 : Cut2 := { pm with aliases := [] }

theorem shiftCount_ofNat {ls : Nat} (h : ls < 64) : shiftCount .W64 (BitVec.ofNat 64 ls) = ls := by
  simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : ls < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
    show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- The words of a sub-block. -/
theorem shl_ofNat {n ls : Nat} (h : ls < 64) (hn : n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 ls) = BitVec.ofNat 64 (n * 2 ^ ls) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [shiftCount_ofNat h, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hn]

/-- The shift count, as the code masks it. -/
theorem mask63 {ls : Nat} (h : ls < 64) : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 ls))
    (BitVec.ofNat 64 63) = BitVec.ofNat 64 ls :=
  (by decide +kernel : ∀ x < 64, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x))
    (BitVec.ofNat 64 63) = BitVec.ofNat 64 x) ls h

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- A cut with the seven regions alone has no eighth. -/
theorem no8 (hrs : c.rs.length = 7) {r : Nat} (hr : 7 ≤ r) {b : BitVec 64} {z : Nat}
    (h : (c.regions g)[r]? = some (b, z)) : False := by
  have := regions_lt (B := c.toCut) h
  omega

theorem argR_at (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {r : Nat} (hr : r = 53 ∨ r = 101) :
    ∃ g, g 20 = off (rspOf m0) 8 ∧ At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (argR r)
      (Allocd rt σ0 m0 [] [] []) g ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) := by
  have hA := arg_at (k := k) hW hS
  obtain ⟨hdf, hkx, -, σ, hrt, hlive, -⟩ := hA.p
  have h20 := gA_arg (k := k) hW hS
  refine ⟨_, h20, hA.next (B := argR r) hA.m hA.pc (σ := []) (p := 7) (lim := [])
    (by rcases hr with rfl | rfl <;> decide +kernel) (fresh2_none (by show 7 ≤ 7; decide)) (fun q hq => ?_)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
      (by rcases hr with rfl | rfl <;> decide +kernel) h)) .inr)
    ⟨hdf, hkx, nofun, σ, hrt, hlive, nofun⟩⟩
  obtain rfl := List.mem_singleton.mp hq
  show gA k m0 17 + BitVec.ofInt 64 616 = gA k m0 20 + BitVec.ofInt 64 0
  rw [h20, base17 hA, show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]
  exact (BitVec.add_zero _).symm

/-- The seven-region cuts are standard. -/
theorem std7 (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hrs : c.rs.length = 7) : StdCut 608 8 [1] [] σ0 S m0 c g :=
  std1_cut hW hS hA hc fun _ _ hb => (no8 hrs (Nat.le_refl 7) hb).elim

sym_walk wCap := run code jtP cutsP arg1.i arg1.S

/-- **From the entry to the `malloc` of the places.** -/
theorem cap_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Before rt S σ0 N start deep n lane ps xs w m0) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pm0
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixB N deep n ps.length) 24 (8 * ps.length)) g st
      (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hS : 608 ≤ S := by omega
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  obtain ⟨g, h20, hA⟩ := argR_at (k := k) hW1 hS (.inl rfl)
  have hc : Std1 arg1 = true := by decide +kernel
  have hstd := std7 hW1 hS hA hc rfl
  have hcl := hW1.cnt_lt
  have hp0 := hW1.ps0
  have hN := hW.N_le
  have hdN := hW.deep_le
  have b2 : (arg1.envAt k g m0).base 2 = reg m0 .rsi := Env.base_eq (n := 48) (region1_eq hA hc (by decide))
  have b3 : (arg1.envAt k g m0).base 3 = reg m0 .rdx := Env.base_eq (n := 72) (region1_eq hA hc (by decide))
  have b6 : (arg1.envAt k g m0).base 6 = off (rspOf m0) 8 := Env.base_eq (n := 8) (region1_eq hA hc (by decide))
  have l0 : (Sym.load 3 0 8).eval (arg1.envAt k g m0) = BitVec.ofNat 64 1 :=
    load_usize b3 (by rw [off, BitVec.add_zero]; exact hW.tag)
  have l8 : (Sym.load 3 8 8).eval (arg1.envAt k g m0) = BitVec.ofNat 64 N := load_usize b3 hW1.cwN
  have l40 : (Sym.load 2 40 8).eval (arg1.envAt k g m0) = BitVec.ofNat 64 N := load_usize b2 hW1.dim
  have l16 : (Sym.load 3 16 8).eval (arg1.envAt k g m0) = BitVec.ofNat 64 n := load_usize b3 hW1.cwn
  have l32 : (Sym.load 3 32 8).eval (arg1.envAt k g m0) = BitVec.ofNat 64 deep := load_usize b3 hW.deepAt
  have l6 : (Sym.load 6 0 8).eval (arg1.envAt k g m0) = BitVec.ofNat 64 ps.length :=
    ProverX64V3Clmul.Trace.eval_load (by rw [b6, BitVec.add_zero]; exact hW1.cnt)
  have hls : (Sym.bin .sub .W64 (.load 2 40 8) (.load 3 32 8)).eval (arg1.envAt k g m0) = BitVec.ofNat 64 (N - deep) :=
    sub_ev l40 l32 hdN
  have hls6 : (Sym.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.load 2 40 8) (.load 3 32 8))) (.lit 63)).eval
      (arg1.envAt k g m0) = BitVec.ofNat 64 (N - deep) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 ((Sym.bin .sub .W64 (.load 2 40 8) (.load 3 32 8)).eval
      (arg1.envAt k g m0))) (BitVec.ofNat 64 63) = _
    rw [hls]
    exact mask63 (by omega)
  have hsub : (Sym.bin .shl .W64 (.load 3 16 8) (.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.load 2 40 8)
      (.load 3 32 8))) (.lit 63))).eval (arg1.envAt k g m0) = BitVec.ofNat 64 (n * 2 ^ (N - deep)) := by
    show BinOp.apply .shl .W64 ((Sym.load 3 16 8).eval (arg1.envAt k g m0)) ((Sym.bin .and .W32 (.un .trunc .W32
      (.bin .sub .W64 (.load 2 40 8) (.load 3 32 8))) (.lit 63)).eval (arg1.envAt k g m0)) = _
    rw [l16, hls6]
    exact shl_ofNat (by omega) hW1.cwn.1
  refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wCap ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h : (!(SBool.cmp .eq .W64 (.load 3 8 8) (.load 2 40 8)).eval (arg1.envAt k g m0)) = true := hc1.1
    rw [eq_ev l8 l40 hW1.cwN.1 hW1.cwN.1] at h
    simp at h
  · have h := (zero_test (.load 3 0 8) hc1.1).mp rfl
    rw [l0] at h
    exact absurd h (by decide)
  · have h : (!(low .W32 ((Sym.load 3 0 8).eval (arg1.envAt k g m0)) == low .W32 (BitVec.ofNat 64 1))) = true := hc1.1
    rw [l0] at h
    exact absurd h (by decide)
  · have h := (zero_test (.load 6 0 8) hc1.1).mp rfl
    rw [l6] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have hdi : (reg st1.data .rdi).toNat = 8 * ps.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .mul .W64 (.load 6 0 8) (.lit 8)) rfl,
        mul_ev (env := arg1.envAt k g m0) (n := 8) l6 rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mul_comm]
    refine Eventually.mono (malloc_call_of_rt (fun _ h => h) (fun _ h => .inl (.inl h)) (fun _ h => .inl h)
      (B := pm0) hC hSr hmal hA hstd (by decide +kernel) (by decide) hm hpc rfl rfl hdi
      (σs := [(21, .load 6 0 8), (22, .load 3 16 8), (23, .bin .sub .W64 (.load 2 40 8) (.load 3 32 8)),
        (25, .load 3 32 8),
        (26, .bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.load 2 40 8) (.load 3 32 8))) (.lit 63)),
        (36, .load 2 40 8), (37, .bin .shl .W64 (.load 3 16 8) (.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64
          (.load 2 40 8) (.load 3 32 8))) (.lit 63)))]) (j := 24) (p := 7) (lim := [(0, 0, 608)]) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide)
      (fix' := (20, off (rspOf m0) 8) :: fixB N deep n ps.length) (fun p hp d => ?_) (by omega)
      (ProverAsm.Runtime.CallRule.of hW1.al hW1.df))
      fun st2 h => ⟨_, h⟩
    simp only [fixB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h20
    · exact l6
    · exact l16
    · exact hls
    · exact l32
    · exact hls6
    · exact l40
    · exact hsub

sym_walk wPm := run code jtP cutsP pm.i pm.S

/-- **From the `malloc` of the places to 1174**: a null block ends at `handle_error`; else the loops fill it. -/
theorem pm_step (hp : Placed code k) (hW : Before rt S σ0 N start deep n lane ps xs w m0) (hS : 608 ≤ S)
    (hA0 : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pm0
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixB N deep n ps.length) 24 (8 * ps.length)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ Filled1 k rt S σ0 m0 N deep n ps st') st := by
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  have hsz := hW1.size
  have hn0 := hW1.n0
  have hcl : ps.length < 2 ^ 60 := by
    have : 1 * ps.length ≤ n * ps.length := Nat.mul_le_mul_right _ hn0
    omega
  have hp0 := hW1.ps0
  have hN := hW.N_le
  obtain ⟨g, hA⟩ : ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pm
      (AllocdPost rt σ0 m0 [] [] ((20, off (rspOf m0) 8) :: fixB N deep n ps.length) 24 (8 * ps.length)) g st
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
  have f : ∀ p ∈ fixB N deep n ps.length, g p.1 = p.2 := fun p hp => f' p (List.mem_cons_of_mem _ hp)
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
    refine Eventually.mono (run16 hp hW hS ((ps.length / 16 * 16 - 16) / 16) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := p16) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT, hmk, ?_, rfl, ?_, ?_⟩))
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
    refine Eventually.mono (run4 hp hW hS ((ps.length / 4 * 4 - 4) / 4) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := p4) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT, hmk, rfl, ?_⟩))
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
    exact Eventually.mono (run1 hp hW hS (ps.length - 1) 0 (by omega) _ _
      (to_turn hW1 hS hA hc hno hm (B := p1) hpc hok (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl hT hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT, hmk, rfl⟩))
      fun _ h => .inr h

/-- **From the entry to the filled places.** -/
theorem places_filled (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Before rt S σ0 N start deep n lane ps xs w m0) :
    Eventually (step1 Host.exe) (fun st => AllocAbort st ∨ Filled1 k rt S σ0 m0 N deep n ps st) ⟨m0, Host.addrOf k⟩ :=
  Eventually.bind (cap_step hp hmal hSr hW) fun _ ⟨_, h⟩ => pm_step hp hW (by omega) h

end

end

#guard_axioms places_filled

end ProverAsm.Commit.X64.Rows
