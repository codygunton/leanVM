module

public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Call
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Iv.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s IV phase: the IV's input and its hash

At `bk`, the version tag stored into the block and the stacked words copied after it (`memcpy`;
`bk_mc`); at `mc`, `keccak_hash` of the block into `456(%rsp)` (`mc_kh`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wBk := run ProverX64V3Clmul.Isa.ProgramNew.code [] ivCuts bk.i bk.S

/-- The block's address, kept across `memcpy`. -/
def σBk : List (Nat × Sym) := [(73, .ptr 11 0)]

theorem versionTag_length : LeanVM.Protocol.Verifier.versionTag.length = 9 := by
  rw [versionTag_eq]; rfl

/-- The `9 + 128 n` bytes the IV hashes. -/
abbrev ivIn (prog : List ProverAsm.Model.Execute.Op) : List UInt8 :=
  LeanVM.Protocol.Verifier.versionTag ++ stackedBytes prog

theorem ivIn_length (prog : List ProverAsm.Model.Execute.Op) :
    (ivIn prog).length = 9 + 128 * prog.length := by
  rw [List.length_append, versionTag_length, stackedBytes_length]

/-- A byte of the `n` bytes from `b + o` is one of the `o + n` from `b`. -/
theorem inRange_sub {b a : BitVec 64} {o n : Nat} (hnw : NoWrap b (o + n))
    (h : InRange (b + BitVec.ofNat 64 o) n a) : InRange b (o + n) a := by
  have hn : 0 < n := by unfold InRange at h; omega
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb] at h
  rw [inRange_iff hnw]
  omega

/-- `StackOk` with fewer bytes. -/
theorem StackOk.zero {m : MachineData} {n : Nat} (h : StackOk m n) : StackOk m 0 := by
  obtain ⟨h0, h1, hm⟩ := h
  refine ⟨Nat.zero_le _, h1, fun i hi => ?_⟩
  have := hm (n + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  simpa using this

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **The tag at `bk`'s leaf.** -/
theorem tag_bytes {g : Nat → BitVec 64} {st st1 : MachineState}
    (hm : Match (bk.envAt r.k g st.data) wBk.S0 st1.data) :
    BytesAt st1.data.dmem (g 73) LeanVM.Protocol.Verifier.versionTag := by
  rw [versionTag_eq]
  intro i hi
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi
  have hb : (bk.envAt r.k g st.data).regions[11]? = some (g 73, 9) := rfl
  rw [hm.mem 11 (g 73) 9 hb i hi]
  interval_cases i <;> rfl

/-- **`bk`'s step**: the tag stored, the stacked words copied after it (`memcpy`), at `mc`. -/
theorem bk_mc (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code r.k) (hmc : MemcpySpec rt Sc)
    (hS : Sc + fsz ≤ S) (hr : r.Ok rt S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S bk (PBk rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S mc (PMc rt r) g' st') st := by
  have hpre := hr.2
  have hfsz : fsz = 544 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hG, h74, h73, hdf0, σ1, hB⟩ := hA.p
  have hn0 := hG.2.1
  have hn57 := hG.2.2.1
  have h55 := hG.2.2.2.2.2.2.1
  have hib : ib r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
  have hsb : sb r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
  have hibF : ∀ i < 9 + 128 * r.prog.length, Fresh r.σ0 r.m0 (g 73 + BitVec.ofNat 64 i) :=
    (hB.2.2.2.2.1.2 _ (show ib r g ∈ [sb r g, ib r g] by simp)).2.2
  have hnf := hB.2.2.2.2.2.1
  refine At2.walk hp hA (cuts := ivCuts) (jt := []) wBk ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := rsp_call hA (by decide) hm (by decide +kernel)
  have hb11 : (bk.envAt r.k g st.data).regions[11]? = some (g 73, 9) := rfl
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 8), (11, 0, 9)]) (by decide +kernel)
  obtain ⟨-, hnwI0, -⟩ := hB.1.2.1.1.2.2 _ hib
  dsimp only [ib] at hnwI0
  have hl1 : ∀ a, InLim (bk.envAt r.k g st.data) [(0, 0, 8), (11, 0, 9)] a →
      scratchRet r.m0 S a ∨ InRange (g 73) (9 + 128 * r.prog.length) a := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl (lim_stack hpre (by omega) hA (by decide) (lim := [(0, 0, 8)]) (by decide)
        ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr ?_
      rw [inRange_iff hnwI0]
      dsimp only at h1 h2
      omega
  have hB1 : RtB True rt r.σ0 r.m0 [sb r g, ib r g] σ1 st1.data :=
    RtB.write hpre hB hso1 hk1 (ws := [ib r g]) (fun a ha =>
      (hl1 a ha).imp_right fun h => ⟨_, List.mem_singleton_self _, h⟩) (by simp)
  obtain ⟨hmapI, hnwI, -, -, -, -⟩ := hB1.1.2.1.1.2.2 _ hib
  obtain ⟨hmapS, hnwS, -, -, -, -⟩ := hB1.1.2.1.1.2.2 _ hsb
  dsimp only [ib, sb] at hmapI hnwI hmapS hnwS
  have hap : Apart (g 31) (128 * r.prog.length) (g 73) (9 + 128 * r.prog.length) :=
    pairwise_apart hB1.1.2.1.1.2.1 hsb hib fun he => by
      have := congrArg Prod.snd he
      simp only at this
      omega
  -- the leaf's registers
  have hrdi : reg st1.data .rdi = g 73 + BitVec.ofNat 64 9 :=
    (hm.regs .rdi (.ptr 11 9) rfl).trans (eval_ptr hb11 9)
  have hrsi : reg st1.data .rsi = g 31 := hm.regs .rsi (.var 31) rfl
  have hrdx : (reg st1.data .rdx).toNat = 128 * r.prog.length := by
    rw [show reg st1.data .rdx = g 55 from hm.regs .rdx (.var 55) rfl,
      h55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstk : StackOk st1.data Sc := (rtPre_call hpre hS hB1.1 hk0 hrsp).1
  have hdest : ∀ i < 128 * r.prog.length,
      Fresh r.σ0 r.m0 (g 73 + BitVec.ofNat 64 9 + BitVec.ofNat 64 i) := fun i hi => by
    rw [ProverAsm.Model.End.Repr.addr_add]; exact hibF (9 + i) (by omega)
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sc ∧ DataRule rt (CopyMem Sc st1.data) st1.data := by
    refine ⟨?_, hstk, .of_rt (.of_sub hpre.2.2.1 hrsp (by decide) (hm.df.trans hdf0)) (rtPre_call hpre hS hB1.1 hk0 hrsp) fun q hq => ?_⟩
    rotate_left
    · rw [hrdi, hrdx] at hq
      obtain ⟨j, hj, rfl⟩ : ∃ j < _, q = _ + BitVec.ofNat 64 j := ⟨_, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact hB1.1.2.1.1.1 _ hib (9 + j) (by show 9 + j < 9 + 128 * r.prog.length; omega)
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨StackOk.zero hstk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmapI.shift (o := 9) (n' := 128 * r.prog.length) (by omega)
    · exact hmapS
    · exact hnwI.shift (o := 9) (n' := 128 * r.prog.length) (by omega) (by omega)
    · exact hnwS
    · unfold Apart at hap ⊢
      unfold NoWrap at hnwI
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · refine apart_of_bytes (by omega) (by decide) fun i hi j hj he => ?_
      have hs : scratchRet st1.data Sc (rspOf st1.data + BitVec.ofNat 64 j) := by
        have := hstk.1
        have := hstk.2.1
        unfold scratchRet
        rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
          toNat_add_ofNat _ _ (by omega)]
        omega
      exact Fresh.not_stack hpre (hdest i hi) (he ▸ scratch_call hpre hS hrsp hs)
  refine Eventually.mono (At2.call (B := mc) (P' := PMc rt r) (H' := Hp r.σ0 r.m0) hA hm hpc
    hmc hPc rfl (σ := σBk) (res := []) (resM := []) (p := 11) (lim := [(0, 0, 8), (11, 0, 9)])
    (clim := []) (cp := [])
    (Rc := fun a => InRange (g 73 + BitVec.ofNat 64 9) (128 * r.prog.length) a ∨
      scratch st1.data Sc a)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨hrax, hby, hso, hsv⟩, hsd⟩, hk2⟩, hdf2⟩
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hso
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun a =>
      InRange (g 73 + BitVec.ofNat 64 9) (128 * r.prog.length) a ∨ scratch st1.data Sc a) :=
    (hso.trans hsd).mono fun a h => h.elim .inl .inr
  have e73 : gC σBk [] [] (bk.envAt r.k g st.data) st2.data 73 = g 73 :=
    (eval_ptr hb11 0).trans (BitVec.add_zero _)
  have hR : ∀ a, (InRange (g 73 + BitVec.ofNat 64 9) (128 * r.prog.length) a ∨
      scratch st1.data Sc a) → scratchRet r.m0 S a ∨ ∃ b ∈ [ib r g], InRange b.1 b.2 a :=
    fun a h => h.elim (fun h => .inr ⟨_, List.mem_singleton_self _, inRange_sub (o := 9) hnwI h⟩)
      fun h => .inl (scratch_m0 hpre hS hrsp h)
  have hB2 := RtB.write hpre hB1 hso2 hk2 hR (by simp)
  have hsbk : ∀ i < 128 * r.prog.length,
      st2.data.dmem.get? (g 31 + BitVec.ofNat 64 i) = st1.data.dmem.get? (g 31 + BitVec.ofNat 64 i) :=
    fun i hi => hso2 _ fun h => by
      rcases hR _ h with h | ⟨b, hb, hin⟩
      · exact live_off_stack hpre hnf hsb hi h
      · rw [List.mem_singleton] at hb
        subst hb
        exact not_inRange_of_apart hnwS hnwI hap hi hin
  have hG1 : IvG r g st1.data := hG.frame fun i hi => hso1 _ fun h =>
    (hl1 _ h).elim (live_off_stack hpre hnf hsb hi) (not_inRange_of_apart hnwS hnwI hap hi)
  have hG2 : IvG r g st2.data := hG1.frame hsbk
  -- the block's bytes
  have htag : BytesAt st2.data.dmem (g 73) LeanVM.Protocol.Verifier.versionTag := fun i hi => by
    have hi9 : i < 9 := versionTag_length ▸ hi
    rw [hso2 _ fun h => ?_]
    · exact tag_bytes (r := r) hm i hi
    rcases h with h | h
    · unfold NoWrap at hnwI
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
    · exact live_off_stack hpre hnf hib (i := i) (by show i < 9 + 128 * r.prog.length; omega)
        (scratch_m0 hpre hS hrsp h)
  have hwords : BytesAt st1.data.dmem (g 31) (stackedBytes r.prog) := by
    have := bytesAt_of_wordsAt hG1.2.2.2.2.2.2.2.1
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hcopy : BytesAt st2.data.dmem (g 73 + BitVec.ofNat 64 9) (stackedBytes r.prog) := by
    intro i hi
    have hi' : i < 128 * r.prog.length := by rwa [stackedBytes_length] at hi
    rw [hsd _ fun h => Fresh.not_stack hpre (hdest i hi') (scratch_m0 hpre hS hrsp h),
      hby i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hi')]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hwords i hi]
    rfl
  -- the block's first 9 bytes leave the cuts at `mc`: the heap part
  have hcovB : ∀ a, InLim (bk.envAt r.k g st.data) (bk.dirty ++ [(0, 0, 8), (11, 0, 9)] ++ []) a →
      InLim (mc.envAt r.k (gC σBk [] [] (bk.envAt r.k g st.data) st2.data) st2.data) mc.dirty a ∨
        Hp r.σ0 r.m0 (gC σBk [] [] (bk.envAt r.k g st.data) st2.data) a ∨ Out r.σ0 S r.m0 a ∨
        Unm r.m0 a := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    have hq2 : q ∈ ([(0, 0, fsz), (8, 0, 56), (11, 0, 9)] ++ [(0, 0, 8), (11, 0, 9)] ++ []) := hq
    have hcv : ∀ q' ∈ [(0, 0, fsz), (8, 0, 56), (0, 0, 8)],
        covered σBk (exOf [] []) bk mc q' = true := by decide +kernel
    simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq2
    have hin : InLim (bk.envAt r.k g st.data) [q] a := ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
    rcases hq2 with rfl | rfl | rfl | rfl | rfl
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) (hcv _ (by simp)) hin)
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) (hcv _ (by simp)) hin)
    · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 73) (a := a) (n := 9) (by omega) (by omega)
      exact .inr (.inl (hibF i (by omega)))
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) (hcv _ (by simp)) hin)
    · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 73) (a := a) (n := 9) (by omega) (by omega)
      exact .inr (.inl (hibF i (by omega)))
  refine ⟨CallEff.mk (hso2.mono fun a h => .inr (.inl h)) (fun a h => ?_) (fun rr b n hb i hi h => ?_)
      (Kept.toRel hk2) (fun q hq => hsv.1 q hq),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => hcovB a h) (fun h => .inr (.inl h)), ?_⟩
  · rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := inRange_cases (hnwI.shift (o := 9) (n' := 128 * r.prog.length) (by omega) (by omega)) h
      exact Fresh.out (hdest i hi)
    · exact .inl (scratch_out hpre hS hrsp h)
  · -- the callee's footprint misses `bk`'s regions
    by_cases hr11 : rr < 11
    · obtain ⟨hf, hs⟩ := base_byte hpre hS hA (by decide) hrsp hr11 hb hi
      rcases h with h | h
      · obtain ⟨j, hj, he⟩ := inRange_cases (hnwI.shift (o := 9) (n' := 128 * r.prog.length) (by omega) (by omega)) h
        exact hf (he ▸ hdest j hj)
      · exact hs h
    · have hr : rr = 11 := by
        have := regions_lt (B := bk.toCut) hb
        have : bk.rs.length = 12 := rfl
        omega
      subst hr
      rw [hb11, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rcases h with h | h
      · unfold NoWrap at hnwI
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
        omega
      · exact live_off_stack hpre hnf hib (i := i) (by show i < 9 + 128 * r.prog.length; omega)
          (scratch_m0 hpre hS hrsp h)
  · refine ⟨⟨hG2.ghosts (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩), h74, by rw [e73]; exact h73, ⟨hdf2, σ1, ?_⟩⟩, ?_⟩
    · have hlist : [sb r (gC σBk [] [] (bk.envAt r.k g st.data) st2.data),
          ib r (gC σBk [] [] (bk.envAt r.k g st.data) st2.data)] = [sb r g, ib r g] := by
        simp only [ib, e73]
        rfl
      rw [hlist]
      exact hB2
    · rw [e73]
      exact bytesAt_append htag (by rw [versionTag_length]; exact hcopy)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
