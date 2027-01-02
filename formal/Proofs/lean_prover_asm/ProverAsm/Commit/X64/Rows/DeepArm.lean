module

public import ProverAsm.Commit.X64.Rows.DeepEnd
public import ProverAsm.Commit.X64.Rows.DeepJob
public import ProverAsm.Commit.X64.Rows.PartsGrow
public import ProverAsm.Commit.X64.Rows.PlacesEntry

/-!
# `rows` of a codeword kept before its deep layers, but for its job

- `JobDone`: what the dispatch of `built_rows` leaves at 1528, from the machine at 1386.
- `deep_join`: from there to the return and `RowsPost`.
- `before_run`: from the entry to the return, if the dispatch goes from 1386 to `JobDone`.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)

set_option Elab.async false

@[expose] public section

/-- **The end of the job**, at 1528, from the machine `st1` at 1386 with the runtime at `σ1`: the runtime and the pool
as the statement's `DispatchRt` says, the memory that stays, the rows of each part in the output, the registers, and the
frame but for the dispatch's words. -/
structure JobDone [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ1 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (m0 : MachineData) (O : BitVec 64 → Prop) (x : BrArgs) (st1 st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1528)
  df : st.data.df = false
  rsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 600
  regs : ∀ r ∈ [Reg64.rbp, .r13, .r14, .r15], reg st.data r = reg st1.data r
  rt : ∃ σ2 ls, DispatchRt rt σ1 σ2 pool wp cell T sc [] ls { m0 with dmem := st1.data.dmem } st.data ∧
    NewLiveIn σ1 σ2 T sc.lines ls []
  kept : KeptOff (RtMem σ1 T sc.lines st1.data.dmem) st1.data.dmem st.data.dmem
  same : SameOutside st1.data.dmem st.data.dmem
    (fun q => DispatchMem S σ1 pool wp T sc { m0 with dmem := st1.data.dmem } q ∨ O q)
  rows : ∀ i < x.cnt, x.Good i st.data.dmem
  frame : ∀ i, 8 ≤ i → i < 616 → (i < 32 ∨ 48 ≤ i) → (i < 64 ∨ 68 ≤ i) →
    st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {xs : List K}
  {w ev tb : BitVec 64} {m0 : MachineData} {ls : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)}

/-- **No dispatch writes the return address.** -/
theorem ret_off (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) (hC : Ctx 608 S [] σ0 m0) {i : Nat} (hi : i < 8) :
    ¬DispatchMem S σ0 pool wp T sc m0 (rspOf m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hat := Sym.toNat_add_ofNat (rspOf m0) i (by omega)
  have hin : scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := by
    show InRange _ _ _
    rw [inRange_iff (by omega)]
    omega
  obtain ⟨hm, ho⟩ := stack_ok hC hin
  rintro (h | h | h | (h | ⟨hT, h⟩) | (h | h | h))
  · have h : InRange _ _ _ := h
    rw [inRange_iff (by omega)] at h
    omega
  · exact ho h
  · exact not_none_of_some hm h
  · exact (shared_safe hpre (.inl (.inl h)) hm).stack hin
  · refine (shared_safe hpre (.inr ?_) hm).stack hin
    rcases h with h | ⟨j, -, hj, h⟩
    · exact .inr ⟨hT, h⟩
    · exact .inl ⟨j, hj, .inr h⟩
  · obtain ⟨j, hj, h⟩ := h
    exact hmore.dispatch.2.1 _ (Ood.inScratch_regions hj h) hin
  · exact ho h
  · exact not_none_of_some hm h

/-- **From the end of the job to the return.** -/
theorem deep_join {cap : Nat} {parts : List (Nat × Nat)} {g : Nat → BitVec 64} {st1 st : MachineState}
    (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hmore : RowsMore S σ0 T pool wp sc N n ps m0)
    (hW : Before rt S σ0 N start deep n lane ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dq (AtDn rt σ0 m0 N deep n ps cap parts) g st1 (rtRel σ0.own))
    (hl : σ.live = [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)] ++ σ0.live)
    (hs : Since rt S σ0 T pool wp cell sc m0 σ sc.lines [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)]
      (InRange (reg m0 .rdi) 24) { m0 with dmem := st1.data.dmem })
    (hd : JobDone k rt S σ T pool wp cell sc m0 (InRange (g 40) (8 * (n * ps.length)))
      (deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts) st1 st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      RowsPost rt S σ0 T pool wp cell sc N start n lane ps m0 st'.data) st := by
  have hS : 608 ≤ S := by omega
  have hC := hW.ctx hS
  have hsz := hW.size
  obtain ⟨hR, h55, h54⟩ := hA.p
  have hB := hR.arm.blks
  have hrt0 : RtAt rt σ0 m0.dmem := ⟨hpre.2.2.1.2.1, hpre.2.2.1.2.2.1, hpre.2.2.1.2.2.2.2.1⟩
  obtain ⟨σ2, ls, hD, hn⟩ := hd.rt
  have hla1 := hs.disp.1.2.1
  have hmem1 : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], b ∈ σ.live := fun b hb => by
    rw [hl]; exact List.mem_append_left _ hb
  have hnew : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], ∀ i < b.2,
      σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) := fun b hb i hi => hB.new hb hi
  have hnl : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], b ∉ σ0.live := fun b hb hb0 => by
    have hbm := hrt0.2.1.2.2 b hb0
    exact (hnew b hb 0 hbm.2.2.2.2.1).elim (hrt0.2.1.1 b hb0 0 hbm.2.2.2.2.1)
      (not_none_of_some (hbm.1 0 hbm.2.2.2.2.1))
  have hpos : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], 0 < b.2 := fun b hb =>
    (hla1.2.2 b (hmem1 b hb)).2.2.2.2.1
  -- no line of a scratch is one of the three
  have hold : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], ∀ i < T, b ≠ lineBlock (sc.lines i) :=
    fun b hb i hi he => by
      have h0 := hpos b hb
      refine hnl b hb ?_
      rw [he] at h0 ⊢
      refine (hpre.2.2.2.1.1.2.2.2.1 i hi).2.1 ?_
      unfold lineBlock lineBytes at h0
      omega
  have hline : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], ∀ i < T, b ≠ lineBlock (ls i) :=
    fun b hb i hi he => by
      have h0 := hpos b hb
      have hbl := hmem1 b hb
      have hbm := hla1.2.2 b hbl
      have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_lt h0
      have hx := hD.2.2.2.2.1 i hi (b.1 + BitVec.ofNat 64 0) (by rw [← he]; exact hin)
      rcases hx with (h | h | ⟨j, hj, h⟩) | h
      · exact hla1.1 b hbl 0 h0 h
      · exact not_none_of_some (hbm.1 0 h0) h
      · have hjl : lineBlock (sc.lines j) ∈ σ.live := by
          rw [hl]
          refine List.mem_append_right _ ((hpre.2.2.2.1.1.2.2.2.1 j hj).2.1 ?_)
          unfold InRange lineBlock lineBytes at h
          omega
        exact live_not_both hla1 hbl hjl (hold b hb j hj) hin h
      · exact not_inRegions_nil h
  have hs1 := hs.step (W' := InRange (g 40) (8 * (n * ps.length)))
    (m' := { m0 with dmem := st.data.dmem }) (freed := [])
    (bs' := [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)]) hrt0 hpre.2.2.2.1 rfl hD
    (fun q hq hm => hd.kept q (fun h => hq (.inl h)) hm)
    (hd.same.mono fun q hq => hq.imp id .inr) (fun q hq => absurd hq not_inRegions_nil) (fun b hb => by cases hb)
    (fun b hb hor => by
      by_cases hb1 : b ∈ σ.live
      · rcases hs.new b hb1 hor with h | h
        · exact .inl h
        · exact (hn b hb (.inr h)).elim (fun h => by cases h) .inr
      · exact (hn b hb (.inl hb1)).elim (fun h => by cases h) .inr)
  have hlive : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], b ∈ σ2.live := fun b hb =>
    hD.2.1 b (hmem1 b hb) (fun hbl => by
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hbl
      exact hold b hb i (List.mem_range.mp hi) he.symm) (fun h => by cases h)
  have hap := hB.apart
  have ha01 := (List.pairwise_cons.mp hap).1 (outB n ps.length g) List.mem_cons_self
  have ha02 := (List.pairwise_cons.mp hap).1 (g 24, 8 * ps.length) (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha12 := (List.pairwise_cons.mp (List.pairwise_cons.mp hap).2).1 (g 24, 8 * ps.length) List.mem_cons_self
  have hneq : ∀ {a b : BitVec 64 × Nat}, 0 < a.2 → Apart a.1 a.2 b.1 b.2 → a ≠ b := fun {a b} h0 h he => by
    subst he
    unfold Apart at h
    omega
  have hsub : ∀ b ∈ [partB cap g, (g 24, 8 * ps.length)],
      b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)] := fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hoB : outB n ps.length g ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hstkO : ∀ {q}, scratchRet m0 S q → ¬InRange (g 40) (8 * (n * ps.length)) q := fun {q} hq hin => by
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    obtain ⟨hm, ho⟩ := stack_ok hC hq
    exact (hnew _ hoB j hj).elim ho (not_none_of_some hm)
  -- the frame's words
  have hbase := base17 hA
  have hword : ∀ v ∈ dq.words, v.r = 0 → 8 ≤ v.off → v.off + v.n ≤ 616 → (v.off + v.n ≤ 32 ∨ 48 ≤ v.off) →
      (v.off + v.n ≤ 64 ∨ 68 ≤ v.off) → ∀ i < v.n,
      st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (v.off + i)) =
        some (NativeRustcX64.Sym.byteOf (v.v.eval (dq.envAt k g st1.data)) i) :=
    fun v hv h0 h1 h2 h3 h4 i hi => by
      rw [hd.frame _ (by omega) (by omega) (by omega) (by omega), ← hbase]
      have h := hA.m.known v hv i hi
      rw [h0] at h
      exact h
  have hreg : ∀ r : Reg64, g r.idx = reg m0 r := hA.fixed.regs
  have hre : ∀ r v, dq.S.reg r = some v → reg st1.data r = v.eval (dq.envAt k g st1.data) := hA.m.regs
  have hj : DeepJoined k (n * ps.length) m0 (g 40) (g 54) (partB cap g) (g 24, 8 * ps.length) st :=
    { pc := hd.pc
      df := hd.df
      rsp := hd.rsp
      rbp := by
        rw [hd.regs _ (by simp), hre .rbp (.var 55) rfl]
        show g 55 ≠ 0
        rw [h55]
        intro h
        have h := congrArg BitVec.toNat h
        have h1 := hW.cnt_lt
        have h2 := hW.ps0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
        exact absurd h (by show ps.length ≠ 0; omega)
      r13 := by
        rw [hd.regs _ (by simp), hre .r13 (.var 38) rfl]
        exact hR.tot
      r14 := by
        rw [hd.regs _ (by simp), hre .r14 (.var 41) rfl]
        rfl
      r15 := by
        rw [hd.regs _ (by simp), hre .r15 (.var 24) rfl]
        rfl
      words := by
        have hv : ∀ (o z : Nat) (y : Sym) (v : BitVec 64), (⟨0, o, z, y⟩ : Write) ∈ dq.words →
            y.eval (dq.envAt k g st1.data) = v → 8 ≤ o → o + z ≤ 616 → (o + z ≤ 32 ∨ 48 ≤ o) →
            (o + z ≤ 64 ∨ 68 ≤ o) → ∀ i < z,
            st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (o + i)) =
              some (NativeRustcX64.Sym.byteOf v i) := fun o z y v hy he h1 h2 h3 h4 i hi => by
          rw [← he]
          exact hword _ hy rfl h1 h2 h3 h4 i hi
        have hres : (Sym.ptr 1 0).eval (dq.envAt k g st1.data) = reg m0 .rdi := by
          show (dq.envAt k g st1.data).base 1 + BitVec.ofInt 64 0 = _
          rw [Env.base_eq (region1_eq hA (by decide +kernel) (by decide))]
          exact BitVec.add_zero _
        intro v hv'
        simp only [tailW, List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hv 600 8 (.var 7) _ (by decide) (hreg .rbp) (by decide) (by decide) (by decide) (by decide)
        · exact hv 592 8 (.var 15) _ (by decide) (hreg .r15) (by decide) (by decide) (by decide) (by decide)
        · exact hv 584 8 (.var 14) _ (by decide) (hreg .r14) (by decide) (by decide) (by decide) (by decide)
        · exact hv 576 8 (.var 13) _ (by decide) (hreg .r13) (by decide) (by decide) (by decide) (by decide)
        · exact hv 568 8 (.var 12) _ (by decide) (hreg .r12) (by decide) (by decide) (by decide) (by decide)
        · exact hv 560 8 (.var 1) _ (by decide) (hreg .rbx) (by decide) (by decide) (by decide) (by decide)
        · exact hv 344 8 (.ptr 1 0) _ (by decide) hres (by decide) (by decide) (by decide) (by decide)
        · exact hv 72 8 (.var 40) _ (by decide) rfl (by decide) (by decide) (by decide) (by decide)
        · exact hv 48 4 (.var 54) _ (by decide) rfl (by decide) (by decide) (by decide) (by decide)
      ret := fun i hi => hs1.same _ fun hq => by
        have hstk : scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := by
          obtain ⟨hS0, hS1⟩ := hC.stack
          have hlo := rsp_sub (x := rspOf m0) hS0
          have hat := Sym.toNat_add_ofNat (rspOf m0) i (by omega)
          show InRange _ _ _
          rw [inRange_iff (by omega)]
          omega
        rcases hq with hq | hq | hq
        · exact ret_off hpre hmore hC hi hq
        · obtain ⟨j, hj, he⟩ := InRange.exists hq
          rw [he] at hstk
          exact (hW.mine hS (x := (reg m0 .rdi, 24)) List.mem_cons_self hj).2.2.1 hstk
        · exact hstkO hstk hq
      flag := h54 }
  have hblk := hlive _ hoB
  have hoLive := (hs1.disp.1.2.1.2.2 _ hblk)
  have h8 : (g 40).toNat % 8 = 0 := by
    obtain ⟨_, -, -, hnb⟩ := hB
    exact (hnb _ hoB).2.1
  refine deep_end hp hfree hSr hpre hmore hW.toArmPre hj hs1 (fun q hq => hq) hlive
    (fun b hb i hi => hline b (hsub b hb) i hi) hnew
    ⟨fun h => hneq (hpos _ List.mem_cons_self) ha02 h.symm, fun h => hneq (hpos _ List.mem_cons_self) ha01 h.symm,
      hneq (hpos _ hoB) ha12⟩ h8 (rows_ksAt hoLive.2.1 ?_)
  exact deepJob_rows hW hR.runs hd.rows

/-- **`rows` of a codeword kept before its deep layers**, if its job runs: from the entry to a stop or the return. A stop is a failed
allocation, or the C library's end (`LibAbort`) where a claim on a worker registers a destructor. -/
theorem before_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hmore : RowsMore S σ0 T pool wp sc N n ps m0)
    (hW : Before rt S σ0 N start deep n lane ps xs w m0)
    (hjob : ∀ (cap : Nat) (parts : List (Nat × Nat)) (g : Nat → BitVec 64) (st1 : MachineState) (σ : RtState),
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dq (AtDn rt σ0 m0 N deep n ps cap parts) g st1 (rtRel σ0.own) →
      σ.live = [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)] ++ σ0.live →
      Since rt S σ0 T pool wp cell sc m0 σ sc.lines [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)]
        (InRange (reg m0 .rdi) 24) { m0 with dmem := st1.data.dmem } →
      Eventually (step1 Host.exe) (fun st => (AllocAbort st ∨ LibAbort st) ∨
        JobDone k rt S σ T pool wp cell sc m0 (InRange (g 40) (8 * (n * ps.length)))
          (deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts) st1 st) st1) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      RowsPost rt S σ0 T pool wp cell sc N start n lane ps m0 st.data) ∨ AllocAbort st ∨ LibAbort st) ⟨m0, Host.addrOf k⟩ := by
  have hS : 608 ≤ S := by omega
  have hN := hW.N_le
  refine (places_filled hp hmal hSr hW).bind fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · exact .done _ (.inr (.inl h1))
  refine (parts_run hp hmal hres hSr hW.toArmPre (by omega) h1).bind fun s2 h2 => ?_
  rcases h2 with h2 | h2
  · exact .done _ (.inr (.inl h2))
  refine (dn_step hp hS hW.toArmPre h2).bind fun s3 h3 => ?_
  obtain ⟨cap, parts, g, hA⟩ := h3
  have hc : Std1 dq = true := by decide +kernel
  obtain ⟨σ, hl, hs⟩ := since_base hpre hmore hW.toArmPre hS hc (hW.toArmPre.std7' hS hc hA) (by decide +kernel) hA
    hA.p.1.arm.blks
  refine (hjob cap parts g s3 σ hA hl hs).bind fun s4 h4 => ?_
  rcases h4 with h4 | h4
  · exact .done _ (.inr h4)
  exact (deep_join hp hfree hSr hpre hmore hW hA hl hs h4).mono fun _ h => .inl h

end

end

end ProverAsm.Commit.X64.Rows
