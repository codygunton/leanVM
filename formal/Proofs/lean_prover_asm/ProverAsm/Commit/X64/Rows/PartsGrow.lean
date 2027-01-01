module

public import ProverAsm.Commit.X64.Rows.PartsRun
public import ProverAsm.Commit.X64.Rows.Grow
public import ProverX64V3Clmul.Ntt.Transpose.Lines

/-!
# `rows` of a codeword kept before its deep layers: the growth of the parts' block, and all the parts

`tl_step` goes from the end of a run to the store of its part, perhaps with a growth of the parts' block, and
`parts_run` is the whole code from directive 1174 to 1368: a stop, or all the runs in the parts.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym reserveLbl reserveLbl_eq)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {cap i r : Nat}
  {parts : List (Nat × Nat)}

omit [Host] in
/-- The count of parts that the growth asks for, 1 or 2. -/
theorem grow_more [Kraken.Labels] {env : Env} {b : SBool} :
    1 ≤ ((Sym.bin .sub .W64 (.lit 2) (.ite b (.lit 1) (.lit 0))).eval env).toNat := by
  show 1 ≤ (BinOp.apply .sub .W64 (BitVec.ofNat 64 2)
    (if b.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat
  cases b.eval env <;> decide

omit [Host] in
theorem grow_few [Kraken.Labels] {env : Env} {b : SBool} :
    ((Sym.bin .sub .W64 (.lit 2) (.ite b (.lit 1) (.lit 0))).eval env).toNat ≤ 2 := by
  show (BinOp.apply .sub .W64 (BitVec.ofNat 64 2)
    (if b.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat ≤ 2
  cases b.eval env <;> decide

sym_walk wTl := run code jtQ cutsQ tl.i tl.S

/-- **At the end of a run**: room for its part, or the growth of the block. -/
theorem tl_step (hp : Placed code k) (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : ArmPre rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) tl (AtTl rt σ0 m0 N deep n ps cap i parts r) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) psh
        (AtPsh rt σ0 m0 N deep n ps cap i parts r) g st' (rtRel σ0.own)) ∨
      (∃ cap g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) rsv (AtRsv rt σ0 m0 N deep n ps cap i parts r) g st'
        (rtRel σ0.own)) ∨ AllocAbort st') st := by
  have hS : 608 ≤ S := by omega
  have hC := hW.ctx hS
  have hc : Std1 tl = true := by decide +kernel
  have hstd := hW.std7' hS hc hA
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  obtain ⟨hR, hG, hrun, h50⟩ := hA.p
  have hle := hrun.le
  have hfew := hR.few
  have hlen := hR.len
  have hcap0 := hR.cap0
  have hmul : n * (i + r) ≤ n * ps.length := Nat.mul_le_mul_left _ hle
  rw [Nat.mul_add] at hmul
  have hmr : n * ps.length - n * i - n * r = n * ps.length - n * (i + r) := by rw [Nat.mul_add]; omega
  have e28 : (Sym.var 28).eval (tl.envAt k g st.data) = BitVec.ofNat 64 i := hG.g28
  have e44 : (Sym.var 44).eval (tl.envAt k g st.data) = BitVec.ofNat 64 (ps.length - i) := hG.g44
  have e48 : (Sym.var 48).eval (tl.envAt k g st.data) = BitVec.ofNat 64 (n * ps.length - n * i) := hG.g48
  have e49 : (Sym.var 49).eval (tl.envAt k g st.data) = BitVec.ofNat 64 parts.length := hR.g49
  have e42 : (Sym.var 42).eval (tl.envAt k g st.data) = BitVec.ofNat 64 cap := hR.g42
  have e50 : (Sym.var 50).eval (tl.envAt k g st.data) = BitVec.ofNat 64 r := h50
  have e52 : (Sym.bin .mul .W64 (.var 22) (.var 50)).eval (tl.envAt k g st.data) = BitVec.ofNat 64 (n * r) :=
    mul_ev (env := tl.envAt k g st.data) (a := .var 22) (b := .var 50) hR.arm.g22 h50
  have e51 : (Sym.bin .add .W64 (.var 28) (.var 50)).eval (tl.envAt k g st.data) = BitVec.ofNat 64 (i + r) :=
    add_ev e28 e50
  have e48' : (Sym.bin .sub .W64 (.var 48) (.bin .mul .W64 (.var 22) (.var 50))).eval (tl.envAt k g st.data) =
      BitVec.ofNat 64 (n * ps.length - n * (i + r)) := by
    rw [sub_ev e48 e52 (by omega), hmr]
  have e44' : (Sym.bin .sub .W64 (.var 44) (.var 50)).eval (tl.envAt k g st.data) =
      BitVec.ofNat 64 (ps.length - (i + r)) := by
    rw [sub_ev e44 e50 (by omega), Nat.sub_sub]
  have hl6 := hW.arg_load hS hc hA
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wTl ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_,
    fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · have h : (SBool.cmp .ult .W64 (.var 48) (.bin .mul .W64 (.var 22) (.var 50))).eval (tl.envAt k g st.data) = true :=
      hc1.1
    rw [ult_ev e48 e52 (by omega) (by omega), decide_eq_true_eq] at h
    omega
  · have h : CmpOp.apply .addC .W64 ((Sym.var 28).eval (tl.envAt k g st.data))
      ((Sym.var 50).eval (tl.envAt k g st.data)) = true := hc1.1
    rw [e28, e50, no_carry (by omega)] at h
    cases h
  · exact (not_above e51 hl6 (by omega) (by omega) hle hc1.1).elim
  · have hne : (!(SBool.cmp .eq .W64 (.var 49) (.var 42)).eval (tl.envAt k g st.data)) = true := hc1.1
    rw [eq_ev e49 e42 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
    have hok : edgeOk2 [(33, .bin .add .W64 (.var 41) (.bin .shl .W64 (.bin .add .W64 (.var 49)
          (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4))), (44, .bin .sub .W64 (.var 44) (.var 50)),
        (48, .bin .sub .W64 (.var 48) (.bin .mul .W64 (.var 22) (.var 50))), (51, .bin .add .W64 (.var 28) (.var 50)),
        (52, .bin .mul .W64 (.var 22) (.var 50))] tl psh 7 wTl.S3 [(0, 0, 608)] = true := by decide +kernel
    have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
      (g' := gOf [(33, .bin .add .W64 (.var 41) (.bin .shl .W64 (.bin .add .W64 (.var 49)
          (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4))), (44, .bin .sub .W64 (.var 44) (.var 50)),
        (48, .bin .sub .W64 (.var 48) (.bin .mul .W64 (.var 22) (.var 50))), (51, .bin .add .W64 (.var 28) (.var 50)),
        (52, .bin .mul .W64 (.var 22) (.var 50))] (tl.envAt k g st.data))
      (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
    refine .done _ (.inl ⟨_, to_push hS hW hA hc hm hpc hok (by decide +kernel) (by decide +kernel)
      ⟨h1, ⟨hG.g28, e44', hG.g46, hG.g47, e48', h50, e51, e52⟩, hrun, by omega, ?_⟩⟩)
    show BinOp.apply .add .W64 (g 41) ((Sym.bin .shl .W64 (.bin .add .W64 (.var 49)
      (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)).eval (tl.envAt k g st.data)) = off (g 41) (48 * parts.length)
    rw [part_off (m := parts.length) (by omega) hR.g49]
    exact ProverX64V3Clmul.Trace.add_apply _ _
  · have heq : (!(SBool.cmp .eq .W64 (.var 49) (.var 42)).eval (tl.envAt k g st.data)) = false := hc1.1
    rw [eq_ev e49 e42 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
    have hb0 : (tl.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := hstd.frame'
    have hbT := hR.arm.blks
    have hcapN : (g 42).toNat = cap := by rw [hR.g42, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w42 := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 0) (o := 152) (v := .var 42)
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))) hb0 (by decide)
      (by decide +kernel)
    have w41 := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 0) (o := 160) (v := .var 41)
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self)))) hb0 (by decide) (by decide +kernel)
    rw [show (Sym.var 42).eval (tl.envAt k g st.data) = g 42 from rfl, hcapN] at w42
    refine Eventually.mono (grow_held hC hW.al hSr (l := reserveLbl) (size := 48) (by decide)
      (by rw [reserveLbl_eq]; exact hres) hA hc hstd
      (no_reg (by decide)) hR.arm.df hcap0 (p := g 41) (bs := [outB n ps.length g, (g 24, 8 * ps.length)]) hbT hm hpc
      (B := rsv) rfl rfl (o := 152) (by decide) (by decide)
      ((hm.regs .rdi (.ptr 0 152) rfl).trans (hstd.ptr 152))
      (by rw [show reg st1.data .rsi = _ from hm.regs .rsi (.var 49) rfl, e49, heq])
      (by rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .sub .W64 (.lit 2)
        (.ite (.cmp .ult .W64 (.bin .sub .W64 (.var 44) (.var 50)) (.lit 1)) (.lit 1) (.lit 0))) rfl]
          exact grow_more)
      (by
        have h2 : (reg st1.data .rdx).toNat ≤ 2 := by
          rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .sub .W64 (.lit 2)
            (.ite (.cmp .ult .W64 (.bin .sub .W64 (.var 44) (.var 50)) (.lit 1)) (.lit 1) (.lit 0))) rfl]
          exact grow_few
        have := hW.few
        have := hR.runs.length_le
        omega)
      (hm.regs .rcx (.lit 8) rfl) (hm.regs .r8 (.lit 48) rfl) w42 w41
      (σs := [(44, .bin .sub .W64 (.var 44) (.var 50)),
        (48, .bin .sub .W64 (.var 48) (.bin .mul .W64 (.var 22) (.var 50))), (51, .bin .add .W64 (.var 28) (.var 50)),
        (52, .bin .mul .W64 (.var 22) (.var 50))]) (a := 42) (b := 41) (lim := [(0, 0, 608)])
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ _ j hj => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      (P' := fun g d => ∃ cap, AtRsv rt σ0 m0 N deep n ps cap i parts r g d)
      fun d2 g' hg' hdf2 hs cap' hcap' ha hold hblk => ?_) fun st2 h => ?_
    · simp only [keep7, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · subst hg'
      have hat : PartsAt d2.dmem _ (g 40) (reg m0 .r9) (g 24) n parts :=
        hR.at_.move fun u hu => hold u (by omega)
      refine ⟨cap', ⟨⟨hdf2, fixB_of hR.arm.fix rfl rfl rfl rfl rfl rfl rfl, hblk,
        hR.arm.low.same (bs := [outB n ps.length g]) hs⟩, hR.tot, hR.runs, hat, by omega, by omega, ha, hR.g49⟩,
        ⟨hG.g28, e44', hG.g46, hG.g47, e48', h50, e51, e52⟩, hrun, by omega⟩
    · rcases h with ⟨g', h⟩ | h
      · obtain ⟨cap', hp'⟩ := h.p
        exact .inr (.inl ⟨cap', g', { h with p := hp' }⟩)
      · exact .inr (.inr h)

sym_walk wRsv := run code jtQ cutsQ rsv.i rsv.S

/-- **After the growth**: the store of the part. -/
theorem rsv_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) rsv (AtRsv rt σ0 m0 N deep n ps cap i parts r) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) psh
        (AtPsh rt σ0 m0 N deep n ps cap i parts r) g st' (rtRel σ0.own)) st := by
  have hC := hW.ctx hS
  have hc : Std1 rsv = true := by decide +kernel
  have hstd := hW.std7' hS hc hA
  obtain ⟨hR, hG, hrun, hroom⟩ := hA.p
  have hfew := hR.few
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wRsv ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  have hok : edgeOk2 [(33, .bin .add .W64 (.var 41) (.bin .shl .W64 (.bin .add .W64 (.var 49)
      (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)))] rsv psh 7 wRsv.S0 [(0, 0, 608)] = true := by decide +kernel
  have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
    (g' := gOf [(33, .bin .add .W64 (.var 41) (.bin .shl .W64 (.bin .add .W64 (.var 49)
      (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)))] (rsv.envAt k g st.data))
    (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
  refine .done _ ⟨_, to_push hS hW hA hc hm hpc hok (by decide +kernel) (by decide +kernel)
    ⟨h1, ⟨hG.g28, hG.g44, hG.g46, hG.g47, hG.g48, hG.g50, hG.g51, hG.g52⟩, hrun, hroom, ?_⟩⟩
  show BinOp.apply .add .W64 (g 41) ((Sym.bin .shl .W64 (.bin .add .W64 (.var 49)
    (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)).eval (rsv.envAt k g st.data)) = off (g 41) (48 * parts.length)
  rw [part_off (m := parts.length) (by omega) hR.g49]
  exact ProverX64V3Clmul.Trace.add_apply _ _

/-- **All the parts are made**, at directive 1368. -/
def AllParts (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat)
    (st : MachineState) : Prop :=
  ∃ cap parts g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dn (AtDn rt σ0 m0 N deep n ps cap parts) g st
    (rtRel σ0.own)

/-- **The loop over the runs**, from any position. -/
theorem hd_run (hp : Placed code k) (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : ArmPre rt S σ0 N n ps xs w m0) (hls : N - deep < 64) : ∀ f cap i parts g st, ps.length ≤ i + f →
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) hd (AtHd rt σ0 m0 N deep n ps cap i parts) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ AllParts k rt S σ0 m0 N deep n ps st') st
  | 0, cap, i, parts, g, st, hf, hA => by
    have := hA.p.2.1.lt
    omega
  | f + 1, cap, i, parts, g, st, hf, hA => by
    have hS : 608 ≤ S := by omega
    -- the store of a part, and the runs after it
    have hpsh : ∀ cap r g st, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) psh
        (AtPsh rt σ0 m0 N deep n ps cap i parts r) g st (rtRel σ0.own) →
        Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ AllParts k rt S σ0 m0 N deep n ps st') st :=
      fun cap r g st h => by
        have h0 := h.p.run.pos
        refine (psh_step hp hS hW h).bind fun st1 h1 => ?_
        rcases h1 with ⟨parts, g, h1⟩ | ⟨parts, g, h1⟩
        · exact .done _ (.inr ⟨cap, parts, g, h1⟩)
        · exact hd_run hp hres hSr hW hls f cap (i + r) parts g st1 (by omega) h1
    have htl : ∀ r g st, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) tl
        (AtTl rt σ0 m0 N deep n ps cap i parts r) g st (rtRel σ0.own) →
        Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ AllParts k rt S σ0 m0 N deep n ps st') st :=
      fun r g st h => by
        refine (tl_step hp hres hSr hW h).bind fun st1 h1 => ?_
        rcases h1 with ⟨g, h1⟩ | ⟨cap, g, h1⟩ | h1
        · exact hpsh cap r g st1 h1
        · exact (rsv_step hp hS hW h1).bind fun st2 ⟨g, h2⟩ => hpsh cap r g st2 h2
        · exact .done _ (.inl h1)
    refine (hd_step hp hS hW hls hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨r, g, h1⟩ | ⟨g, h1⟩
    · exact htl r g st1 h1
    · have hlt := h1.p.lt
      exact (inr_run hp hS hW hls (ps.length - i - 2) 1 (by omega) g st1 h1).bind fun st2 ⟨r, g, h2⟩ => htl r g st2 h2

/-- **From the places to the parts**: directives 1174 to 1368. -/
theorem parts_run (hp : Placed code k) (hmal : MallocSpec rt Sr)
    (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : ArmPre rt S σ0 N n ps xs w m0) (hls : N - deep < 64) (h : Filled1 k rt S σ0 m0 N deep n ps st) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ AllParts k rt S σ0 m0 N deep n ps st') st := by
  have hS : 608 ≤ S := by omega
  have hpv : ∀ st, Pv' k rt S σ0 m0 N deep n ps st →
      Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ AllParts k rt S σ0 m0 N deep n ps st') st := fun st h => by
    refine (pv_step hp hS hW h).bind fun st1 h1 => ?_
    rcases h1 with h1 | ⟨r, g, h1⟩
    · exact .done _ (.inl h1)
    · refine (fs_step hp hS hW h1).bind fun st2 h2 => ?_
      rcases h2 with ⟨parts, g, h2⟩ | ⟨i, parts, g, -, h2⟩
      · exact .done _ (.inr ⟨4, parts, g, h2⟩)
      · exact hd_run hp hres hSr hW hls ps.length 4 i parts g st2 (by omega) h2
  refine (qd_step hp hmal hSr hW h).bind fun st1 h1 => ?_
  rcases h1 with h1 | ⟨g, h1⟩
  · exact .done _ (.inl h1)
  refine (om_step hp hS hW h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨g, h2⟩
  · exact .done _ (.inl h2)
  refine (ou_step hp hS hW h2).bind fun st3 h3 => ?_
  rcases h3 with ⟨g, h3⟩ | h3
  · have hlt := h3.p.lt
    refine (f1_run hp hmal hSr hW hls (ps.length - 2) 1 (by omega) g st3 h3).bind fun st4 h4 => ?_
    rcases h4 with h4 | h4
    · exact (f2_step hp hmal hSr hW h4).bind hpv
    · exact hpv st4 h4
  · exact (f2_step hp hmal hSr hW h3).bind hpv

sym_walk wDn := run code jtQ cutsQ dn.i dn.S

/-- **All the parts are made, and the job's words are in the frame**, at directive 1386. -/
def JobReady (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat)
    (st : MachineState) : Prop :=
  ∃ cap parts g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dq (AtDn rt σ0 m0 N deep n ps cap parts) g st
    (rtRel σ0.own)

/-- **The job's words**: directives 1368 to 1386. -/
theorem dn_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0)
    (h : AllParts k rt S σ0 m0 N deep n ps st) :
    Eventually (step1 Host.exe) (JobReady k rt S σ0 m0 N deep n ps) st := by
  obtain ⟨cap, parts, g, hA⟩ := h
  have hC := hW.ctx hS
  have hc : Std1 dn = true := by decide +kernel
  have hstd := hW.std7' hS hc hA
  obtain ⟨hR, h55, h54⟩ := hA.p
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wDn ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : edgeOk2 [] dn dq 7 wDn.S0 [(0, 0, 608)] = true := by decide +kernel
  have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
    (g' := gOf [] (dn.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
  exact .done _ ⟨cap, parts, _, to_edge hA hc hm (B := dq) hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
    (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide)) ⟨h1, h55, h54⟩⟩

end

end

end ProverAsm.Commit.X64.Rows
