module

public import ProverAsm.Bus.X64.Fams.Msg.Search
public import ProverAsm.Bus.X64.Rms.RunsLoop

/-!
# `fold_and_message_scalar`'s task: the message part's setup

From `e2` the code stores the loops' words (`LF`: the identity pairs' runs' end, the `SplitEq`'s
buffers, lengths, low bits and mask, the stage less `192 · first`, `-8 · first`) and enters the runs'
loop at its head `r427` (`QR4`), or, the task's pairs empty, the final store `f1243` (`QE`).

The message part is `round_message_scalar`'s window algorithm over the task's pairs `first .. stop`
(`Rms`), its pairs' scalars `V`: the message is `rmsWindow 16 pairs identityPairs eq V index`, the
runs' iterator `Rms.ItR` over the identity pairs' runs, the totals `Rms.QF`.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup gOf_low edgeOk2_low endsL pp_endsL flag flag_lit ptr_word)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 shr1 shl4 eq64 ult64 shl4_toNat)
open ProverAsm.Bus.X64.Rms (σE keeps keeps_eval lkAll lkAll_eval ItR PastJ QF QF_zero fR hi lo skipN
  rmsWindow_fR rmsWindow_empty pastJ_skip lbS_val shl4_eq openSum)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

/-- The `SplitEq`'s `lo` and `hi` buffers, as the entry's memory holds them. -/
def eqLo (m0 : MachineData) : BitVec 64 := word m0.dmem (off (objA m0 6) 8)
def eqHi (m0 : MachineData) : BitVec 64 := word m0.dmem (off (objA m0 6) 32)

/-- The stage less `3072 · index`, from the local area's base `b` and the task `x`, as the code
computes it. -/
def stgV (b x : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BitVec.ofNat 64 712) (BinOp.apply .add .W64 b (UnOp.apply .neg .W64
    (BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 10))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 10)) (BitVec.ofNat 64 2)))))

/-- **The loops' words**, as the setup stored them. -/
structure LF [Kraken.Labels] (identityPairs : List (Nat × Nat)) (eq : SplitEq) (m0 : MachineData)
    (g : Nat → BitVec 64) : Prop where
  fin : g 56 = pairsP m0 + BitVec.ofNat 64 (16 * identityPairs.length)
  hiN : (g 57).toNat = eq.hi.size
  loN : (g 51).toNat = eq.lo.size
  hiP : g 40 = eqHi m0
  loP : g 46 = eqLo m0
  bits : (g 41).toNat = eq.loBits
  mask : g 47 = BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (g 41)
  stage : g 39 = stgV (g 22) (g 3)
  neg : g 53 = UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (g 3) (BitVec.ofNat 64 7))

/-- **The runs' head** at run `j` of the identity pairs': the loops' words, the position from the
task's first pair and below its last, the iterator at run `j`, the runs from `j` past the position, the message the totals
plus the open runs' sums from it. -/
def QR4 [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF identityPairs eq m0 g ∧ 16 * index ≤ (g 102).toNat ∧ (g 102).toNat < (g 32).toNat ∧
    ∃ T, ItR identityPairs (pairsP m0) (g 100) (flag (g 101) % 2) (g 103) j ∧
      PastJ identityPairs (g 102).toNat j ∧
      rmsWindow 16 pairs identityPairs eq V index =
        add4 T (openSum (g 32).toNat (fR eq V) (g 102).toNat (identityPairs.drop j)) ∧ QF T g d

/-- **The final store**: the totals the message `M`, the output's word (region 17, ghost 106). -/
def QE [Kraken.Labels] (M : Msg) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  QF M g d ∧ g 106 = objA m0 7

theorem f1243_kinds : kindsOk f1243 (ksL 712 ++ [.rd]) 17 = true := by decide +kernel
theorem r427_kinds : kindsOk r427 (ksL 712) 17 = true := by decide +kernel

end

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- The `SplitEq` at the entry: its `lo` and `hi` `Vec`s, its low bits, within the bytes the task
reads. -/
theorem env_eq (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) :
    VecEAt m0.dmem (objA m0 6) (eqLo m0) eq.lo.toList ∧
      VecEAt m0.dmem (off (objA m0 6) 24) (eqHi m0) eq.hi.toList ∧
      UsizeAt m0.dmem (off (objA m0 6) 72) eq.loBits ∧ Within inp (objA m0 6) 80 := by
  obtain ⟨a, b, c, v, x, ip, e, o, -, -, -, -, -, -, h6, -, -, -, -, -, -, -,
    ⟨⟨-, -, hbits⟩, we, lp, hp, hlo, hhi, -, -⟩, -⟩ := env_m0 hpre
  have e6 : objA m0 6 = e := ptr_word h6
  have elo : eqLo m0 = lp := by
    obtain ⟨⟨_, -, h8, -⟩, -⟩ := hlo; rw [eqLo, e6]; exact ptr_word h8
  have ehi : eqHi m0 = hp := by
    obtain ⟨⟨_, -, h8, -⟩, -⟩ := hhi; rw [eqHi, e6]
    have := ptr_word h8; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [elo, ehi, e6]
  exact ⟨hlo, hhi, hbits, we⟩

/-- The output's word at the entry: the environment's word 7 points to it, it holds `dst`. -/
theorem env_out (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) :
    PtrAt m0.dmem (off (reg m0 .rsi) 56) (objA m0 7) ∧ UsizeAt m0.dmem (objA m0 7) dst.toNat ∧
      NoWrap (objA m0 7) 8 ∧ Within inp (objA m0 7) 8 := by
  obtain ⟨a, b, c, v, x, ip, e, o, -, -, -, -, -, -, -, h7, -, -, -, -, -, -, -, hod, -, -, -, -, -, -, -, -, nwo,
    -, -, -, -, wo⟩ := env_m0 hpre
  have e7 : objA m0 7 = o := ptr_word h7
  rw [e7]
  exact ⟨h7, hod, nwo, wo⟩

/-- The output's word: read-only data. -/
theorem out_inK (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) :
    InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 .rd (objA m0 7) 8 := by
  obtain ⟨-, hu, hnw, hw⟩ := env_out hpre
  exact inK_inp hnw (fun i hi => ProverAsm.Bus.X64.FoldWindow.usize_some hu hi) hw

/-- **The loads of the `SplitEq`'s words** (regions 15, 16) at a cut from `f` on. -/
theorem eq_loads (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) {A : Cut2} {loc : Nat} (hA : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) :
    (A.envAt k g d).load 15 8 8 = eqLo m0 ∧ (A.envAt k g d).load 15 16 8 = BitVec.ofNat 64 eq.lo.size ∧
      (A.envAt k g d).load 15 32 8 = eqHi m0 ∧ (A.envAt k g d).load 15 40 8 = BitVec.ofNat 64 eq.hi.size ∧
      (A.envAt k g d).load 16 0 8 = BitVec.ofNat 64 eq.loBits := by
  obtain ⟨⟨⟨cl, -, l8, l16, -⟩, -⟩, ⟨⟨ch, -, h8, h16, -⟩, -⟩, hb, hw⟩ := env_eq hpre
  have b15 : (A.envAt k g d).base 15 = objA m0 6 := by rw [base_of hA (by decide)]; exact hB.obj 6 (by decide)
  have b16 : (A.envAt k g d).base 16 = off (objA m0 6) 72 := by rw [base_of hA (by decide)]; exact hB.lb
  have sh : ∀ t u : Nat, off (off (objA m0 6) t) u = off (objA m0 6) (t + u) := by
    intro t u; rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ld : ∀ (o : Nat) (n : Nat), o + 8 ≤ 80 → UsizeAt m0.dmem (off (objA m0 6) o) n →
      (A.envAt k g d).load 15 o 8 = BitVec.ofNat 64 n := fun o n ho hu =>
    load_inp hpre hS hB rfl (a := off (objA m0 6) o) (by rw [b15]) (within_sub hw ho) hu
  rw [sh] at h8 h16
  refine ⟨?_, ld 16 _ (by omega) l16, ?_, ld 40 _ (by omega) h16,
    load_inp hpre hS hB rfl (a := off (objA m0 6) 72) (by rw [b16]; exact BitVec.add_zero _)
      (within_sub hw (by omega)) hb⟩
  · have := ld 8 _ (by omega) l8
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  · have := ld 32 _ (by omega) h8
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this

/-- The environment's word 7, loaded at a cut from `f` on: the output's word's address. -/
theorem out_load (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {A : Cut2} {loc : Nat} (hA : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (hf : Fixed m0 48 g) :
    (Sym.load 2 56 8).eval (A.envAt k g d) = objA m0 7 := by
  have e4 : (A.envAt k g d).base 2 = reg m0 .rsi := by rw [base_of hA (by decide)]; exact hf.regs .rsi
  show Env.load _ 2 56 8 = _
  rw [load_inp hpre hS hB rfl (a := off (reg m0 .rsi) 56) (by rw [e4])
    (fun i hi => by
      have := (envblk_facts hpre).2.2 (56 + i) (by omega)
      rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]) (env_out hpre).1,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
theorem stop_hi {g : Nat → BitVec 64} (tq : TQ pairs rows index m0 g) : (g 32).toNat = hi 16 pairs index := tq.1

/-- **The setup**: the runs' head at the first run not skipped, or the final store with the task's
pairs empty. -/
theorem e2_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) (V : Array E) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 e2
      (SP identityPairs m0 (Q80 identityPairs (16 * index))) g st) :
    Eventually C.tr (fun st' => ∃ g',
      AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
        (QE (rmsWindow 16 pairs identityPairs eq V index) m0) g' st' ∨
      ∃ j, AtM pairs rows identity values r identityPairs eq dst index S k m0 r427
        (fun g d => QR4 pairs identityPairs eq V index m0 j g d) g' st') st := by
  obtain ⟨hB, tq, mq, sq, h36⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨h16, hp59, -, -⟩ := sizes hpre
  obtain ⟨-, hR, -⟩ := env_pairs hpre
  let env := e2.envAt k g st.data
  have hfirst : (first.eval env).toNat = 16 * index := first_toNat (g3_index hpre hf) (by omega)
  have hstop := stop_hi tq
  have hfx : ∀ {σ : List (Nat × Sym)} {Sy : SState} {B : Cut2}, edgeOk2 σ e2 B 17 Sy limM = true →
      Fixed m0 48 (gOf σ env) := fun hok =>
    hf.of_low fun j hj => by rw [gOf_low (edgeOk2_low hok) hj]; rfl
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [r427.i, f1243.i]) (jt := jumpTargets) wE2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the task's pairs empty: the final store
    have hle : (g 32).toNat ≤ 16 * index := by
      have := hc.1
      change (!CmpOp.apply .ult .W64 (first.eval env) (g 32)) = true at this
      rw [ult64, hfirst] at this; simpa using this
    have hok := eE2_0
    have ht := tE2_1243
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hk⟩ := ht
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := e2) rfl hA.wf hf hB.g22 hm hok hk tq mq
    have g106 : gOf (σE wE2.S0 f1243 17 34) env 106 = objA m0 7 := by
      rw [lkAll_eval hl (j := 106) (T := .load 2 56 8) (by simp)]
      exact out_load hpre (by omega) (A := e2) rfl hB hf
    have h0 : ∀ j, 120 ≤ j → j < 132 → gOf (σE wE2.S0 f1243 17 34) env j = 0#64 := fun j h1 h2 => by
      rw [lkAll_eval hl (j := j) (T := .lit 0) (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨j - 120, List.mem_range.mpr (by omega), by rw [show 120 + (j - 120) = j by omega]⟩))]
      rfl
    refine .done _ ⟨_, .inl (fstep hpre hS hA (fun h => h.1) (A := e2) (B := f1243) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      dE2_1243 (by decide) cE2_1243 (ksL 712 ++ [.rd]) f1243_kinds rfl (fun j b len hj h => ?_)
      (fun hB' q hq => ?_) (fun q hq => by cases hq)
      ⟨tq', mq', ?_, g106⟩)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := f1243) rfl hj h
      rw [g106]
      exact ⟨out_inK hpre, by decide⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact task_alias rfl hB' tq'.2.2 q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [out_load hpre (by omega) (A := f1243) rfl hB' (hfx hok), ProverAsm.Bus.X64.Rms.base_of (j := 106) (n := 8) rfl, g106,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [rmsWindow_empty (by rw [← hstop]; show _ ≤ index * 16; omega)]
      exact QF_zero _ _ h0
  · -- the runs' head
    have hlt : 16 * index < (g 32).toNat := by
      have := hc.1
      change (!CmpOp.apply .ult .W64 (first.eval env) (g 32)) = false at this
      rw [ult64, hfirst] at this; simpa using this
    have hok := eE2_1
    have ht := tE2_427
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hk⟩ := ht
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := e2) rfl hA.wf hf hB.g22 hm hok hk tq mq
    obtain ⟨eLo, eLoN, eHi, eHiN, eBits⟩ := eq_loads (k := k) (A := e2) (loc := 712) hpre (by omega) rfl hB (d := st.data)
    have lk : ∀ {j : Nat} {T : Sym}, (j, T) ∈ setL → gOf (σE wE2.S1 r427 17 34) env j = T.eval env :=
      fun h => lkAll_eval hl (List.mem_append_left _ h)
    have kv := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := env) hk hj
    have hlb : (lbF.eval env).toNat = eq.loBits := lbS_val eBits hpre.2.2.2.2.2.2.2.1
    have hj : (identityPairs.takeWhile fun r => decide (r.2 ≤ 16 * index)).length ≤ identityPairs.length :=
      (List.takeWhile_sublist _).length_le
    have e102 : (gOf (σE wE2.S1 r427 17 34) env 102).toNat = 16 * index := by
      rw [lk (T := first) (by simp [setL])]; exact hfirst
    refine .done _ ⟨_, .inr ⟨(g 36).toNat, fstep hpre hS hA (fun h => h.1) (A := e2) (B := r427) (locA := 712)
      (locB := 712) rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm
      (fun _ ⟨_, hq, _⟩ => nomatch hq) dE2_427 (by decide) cE2_427 (ksL 712) r427_kinds rfl
      (fun j b len hj h => absurd (no_new (B := r427) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq) ⟨tq', mq', ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e102.ge, ?_, 0, ⟨?_, ?_, fun _ => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩⟩⟩⟩
    · rw [lk (T := .bin .add .W64 (.var 62) (shl4S (.var 61))) (by simp [setL])]
      show BinOp.apply .add .W64 (g 62) (BinOp.apply .shl .W64 (g 61) 4#64) = _
      rw [add64, shl4, shl4_eq, sq.1, sq.2]
    · rw [lk (T := .load 15 40 8) (by simp [setL])]
      show ((e2.envAt k g st.data).load 15 40 8).toNat = _
      obtain ⟨⟨cap, -, -, -, hle, hcap, -⟩, -⟩ := (env_eq hpre).2.1
      rw [eHiN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hle; omega)]
    · rw [lk (T := .load 15 16 8) (by simp [setL])]
      show ((e2.envAt k g st.data).load 15 16 8).toNat = _
      obtain ⟨⟨cap, -, -, -, hle, hcap, -⟩, -⟩ := (env_eq hpre).1
      rw [eLoN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hle; omega)]
    · rw [lk (T := .load 15 32 8) (by simp [setL])]; exact eHi
    · rw [lk (T := .load 15 8 8) (by simp [setL])]; exact eLo
    · rw [lk (T := lbF) (by simp [setL])]; exact hlb
    · rw [lk (T := .bin .shl .W64 (.lit 18446744073709551615) lbF) (by simp [setL]), lk (T := lbF) (by simp [setL])]
      rfl
    · rw [lk (T := stgS) (by simp [setL]), kv 22 (by decide), gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 712) (BinOp.apply .add .W64 (env.base 7 + BitVec.ofInt 64 0) _) = _
      rw [ProverAsm.Bus.X64.Rms.base_of (j := 22) (n := 712) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rw [lk (T := .un .neg .W64 (.bin .shl .W64 (.var 3) (.lit 7))) (by simp [setL]),
        gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]
      rfl
    · rw [e102, kv 32 (by decide)]; exact hlt
    · rw [h36]; exact hj
    · rw [lk (T := .lit 0) (by simp [setL])]; show flag (BitVec.ofNat 64 0) % 2 < 2
      rw [flag_lit (by decide)]; decide
    · rw [lk (T := .bin .add .W64 (.var 62) (shl4S (.var 36))) (by simp [setL])]
      show BinOp.apply .add .W64 (g 62) (BinOp.apply .shl .W64 (g 36) 4#64) = _
      rw [add64, shl4, shl4_eq, sq.2]
    · rw [lk (T := .lit 0) (by simp [setL])] at h
      change flag (BitVec.ofNat 64 0) % 2 = 1 at h
      rw [flag_lit (by decide)] at h; exact absurd h (by decide)
    · rw [e102, h36, ← pp_endsL]; exact pastJ_skip hpre.2.2.2.2.2.1 _
    · rw [add4_eq, zero_add, e102, kv 32 (by decide), show env.vars 32 = g 32 from rfl, hstop, h36, rmsWindow_fR,
        skipN, pp_endsL, lo, Nat.mul_comm]
    · refine QF_zero _ _ fun j h1 h2 => ?_
      rw [lkAll_eval hl (j := j) (T := .lit 0) (List.mem_append_right _ (List.mem_map.mpr
        ⟨j - 120, List.mem_range.mpr (by omega), by rw [show 120 + (j - 120) = j by omega]⟩))]
      rfl

end

end ProverAsm.Bus.X64.Fams
