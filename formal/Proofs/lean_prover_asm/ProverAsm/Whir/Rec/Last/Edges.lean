module

public import ProverAsm.Whir.Rec.Last.Send
public import ProverAsm.Whir.Rec.Kit.WideWalk
public import ProverAsm.Whir.Rec.Kit.Walk2
public import ProverAsm.Whir.Rec.Kit.Sampler
public import ProverAsm.Transcript.X64Tier.CalleesStop
import ProverAsm.Whir.Rec.Kit.GrindCall
import ProverAsm.Heavy

/-!
# The last level's grind and queries: the edges (7692 to 7712)

- `last_grind`: from the last scalar's return to `grind`'s.
- `config_regions`: the configuration's two words and the last level's number of queries, as regions of a walk.
- `last_exit`: no nonce: directive 8212. `last_sample`: a nonce: the sampler's return, directive 7712.
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Grind
open ProverAsm.Statement.Whir (VecUsizesAt)
open ProverAsm.Statement.TranscriptTier (grindStack grindSym grindFound)
open ProverAsm.Transcript.X64Tier.Callees (GrindAllocOffSpec)
open ProverAsm.Transcript.X64Tier.SampleQueries (CallSpec sampleQueriesSym)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverAsm.Model.Transcript (Holds ProverState)

@[expose] public section

/-- **What `grind`'s return has**: the cut's pieces on the sponge, R13 the domain's size, RBX the `ProverState`. -/
structure Ground' [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (i : Nat) (level : Whir.Level)
    (before s : LevelState) (sp : Sponge) (pf : List UInt8) (m : MachineData) : Prop where
  piece : ∃ σ' own, LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own [] sp pf m
  r13 : (reg m .r13).toNat = 2 ^ (s.mu + level.logInvRate)
  rbx : reg m .rbx = a.ps
  span : FrWord m0 400 2 m

end

public section

theorem grind_mem : grindSym ∈ recCallees := callee_of_site 7697 (by decide +kernel) (by decide +kernel)
theorem sample_mem : sampleQueriesSym ∈ recCallees := callee_of_site 7711 (by decide +kernel) (by decide +kernel)

/-- BPL after `movb $1, %bpl`. -/
theorem merge_one (x : BitVec 64) : (BinOp.apply .merge .W8 x 1#64).setWidth 8 = 1#8 := by
  have h : ∀ y : BitVec 8, low .W8 (x.replaceLow y) = y := fun y ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi8 : i < 8 := hi
    simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
    change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
    rw [BitVec.getLsbD_append]
    simp [hi8, show i < 64 by omega]
  exact h (low .W8 1#64)

section
variable [Host] {rt : Runtime} {S Sg N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i j : Nat} {level : Whir.Level} {before s : LevelState} {ptr : BitVec 64} {ps : ProverState} {sp : Sponge} {pf : List UInt8} {s0 st : MachineState} {R : MachineState → Prop}

/-- **From the return of the last `add_scalar` to `grind`'s.** -/
theorem last_grind (hp : Placed recCode k) (hG : GrindAllocOffSpec rt Sg tb cell sc.off) (hn : grindStack Sg + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hi : i ≠ 0) (h1 : 1 ≤ level.logInvRate) (hlen : ps.proof.length < 2 ^ 61)
    (h : Sending rt S σ T pool wp tb cell sc a m0 i level before s ptr j 1 ps st.data) (hpc : st.pc = Host.addrOf (k + 7692)) (hr : Reaches s0 st)
    (cont : ∀ st' sp, Holds ps.fs sp → st'.pc = Host.addrOf (k + 7698) → Reaches s0 st' →
      ((grindFound sp = none ∧ (reg st'.data .rax).setWidth 8 = 1 ∧ Ground' rt S σ T pool wp tb cell sc a m0 i level before s sp ps.proof st'.data) ∨
        ∃ x, grindFound sp = some x ∧ (reg st'.data .rax).setWidth 8 = 0 ∧
          Ground' rt S σ T pool wp tb cell sc a m0 i level before s (Id.run (absorbNonce (m := Id) keccakF1600 sp x)).2 (ps.proof ++ x.toBytes) st'.data) → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨σ', own, sp, hsp, hP⟩ := h.piece
  obtain ⟨lines, hk0⟩ := hP.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := hP.base.transcript
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnd).2.1
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps, BitVec.ofNat 64 (24 * 1)]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk0 hS hp wC oneC hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [cC, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine hk0.rsp.trans ((ptr_slot oneC hg 0).trans ?_).symm
      simp [slot]
    · exact h.r15
  · obtain rfl := List.mem_singleton.mp hw
    exact ps_word ⟨lines, hk0⟩ hP.base.fixed
  · -- no scalar is left
    exfalso
    have hc : (!(low .W64 (BinOp.apply .add .W64 18446744073709551592#64 (BitVec.ofNat 64 (24 * 1))) == low .W64 (0#64))) = true := hl1.2.1.1
    revert hc
    decide
  obtain ⟨-, -, -, -, -, o1, o2, o3, o4, o5⟩ := wC_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS oneC hg hl1 o2 (by omega) o1 (by decide)
  obtain ⟨hs1, hps1⟩ := off_step H hk0 hx1 hbl hps
  have hdi : reg st1.data .rdi = a.ps := leaf_reg hl1 o3
  have hH := heap_of H hk1 hps1 hbl hnb
  obtain ⟨c1, c2, c3⟩ := caps_lt hps1
  have hB := blocks_heapOf c1 c2 c3
  refine call_step (abort_if (hG σ' T pool wp { sc with lines := lines } sp ps.proof s.ps.openings (heapOf pb) htb rfl) hlen) hl1.2.2.1
    (grindPre hE hI htb hk1 (by omega) hn (by decide) hH (fun b hb ↦ hbl b (hB ▸ hb)) (hsp.ground.symm.trans h.ground) hdi) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ stop _ (rec_sub grind_mem hr1 hl1.2.2.1 h1 h2)
  obtain ⟨hq2, hoff⟩ := hq2
  rw [hl1.2.2.2] at hpc2
  obtain ⟨σ2, lines2, v, hk2, hf2, hs2, hsv, hvb, hres⟩ := grind_back (F := recFrame) H hAr hk1 (by omega) hn hps1 hbl hdi hq2 (hdi ▸ hoff) (rsp_back hk1.rsp hsp2)
  have hreg : ∀ r ∈ [Reg64.r12, .r14, .r13], reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    exact (hsv r hc).trans (leaf_reg hl1 (keepsR o5 hr))
  have hstep : ∀ sp' pf', ProverAsm.Statement.Whir.ProverStateAt st2.data.dmem a.ps sp' pf' s.ps.openings (withProof pb v) →
      Ground' rt S σ T pool wp tb cell sc a m0 i level before s sp' pf' st2.data := fun sp' pf' hst ↦
    ⟨⟨σ2, _, hP.grown hi h1 hps hbl hnd hA hs1 hf1 (by decide) hk2 hf2 hs2 hvb hst fun r hr ↦ hreg r (List.mem_append_left [Reg64.r13] hr)⟩, by rw [hreg .r13 (by simp)]; exact h.r13,
      (hsv .rbx rfl).trans (leaf_reg hl1 o4), (hf1.trans hf2).frWord h.span (by decide) (by decide)⟩
  refine cont st2 sp hsp hpc2 hr2 ?_
  rcases hres with ⟨h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩
  · exact .inl ⟨h1, h2, hstep _ _ h3⟩
  · exact .inr ⟨x, h1, h2, hstep _ _ h3⟩

/-! ## The configuration's words -/

/-- The regions of the walk after `grind`, besides the frame. -/
abbrev cfgRegions (a : RecArgs) (i : Nat) : List (BitVec 64 × Nat) := [(off a.config 48, 16), (off a.configBufs.queries (8 * i), 8)]

/-- **The configuration's two words and the last level's number of queries**: as at the entry, off the stack, and apart. -/
theorem config_regions {f : Nat} {lines : Nat → BitVec 64 × Nat} {m : MachineData} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) (hl : a.levels[i]? = some level) :
    Extra S m0 m (cfgRegions a i) ∧ WordAt m.dmem (off a.config 48 + BitVec.ofNat 64 0) 8 a.configBufs.queries.toNat ∧ WordAt m.dmem (off a.config 48 + BitVec.ofNat 64 8) 8 a.levels.length ∧
      WordAt m.dmem (off a.configBufs.queries (8 * i) + BitVec.ofNat 64 0) 8 level.queries := by
  obtain ⟨hqw, hnw, hoff⟩ := queries_word hE hk hl
  obtain ⟨hrt, -, -, -, -, -, hcfg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -⟩ := hE.pre
  obtain ⟨-, -, hc1, hc2, -, -, hw, -⟩ := hcfg
  have hi := (List.getElem?_eq_some_iff.mp hl).1
  rw [List.length_map] at hw
  unfold NoWrap at hw
  have hr : (a.config, 64) ∈ a.regions.tail := by simp [RecArgs.regions, ProverAsm.Statement.Whir.whirConfigBytes]
  have hr' : (a.config, 64) ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
    rw [List.append_assoc]
    exact List.mem_append_left _ (List.mem_of_mem_tail hr)
  have hcw : a.config.toNat + 64 ≤ 2 ^ 64 := (hreg.1 _ hr').1.1
  have e1 : (off a.config 48).toNat = a.config.toNat + 48 := toNat_add_ofNat _ _ (by omega)
  have e2 : (off a.configBufs.queries (8 * i)).toNat = a.configBufs.queries.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ {q}, InRange (off a.config 48) 16 q → InRange a.config 64 q := fun h ↦ inRange_off h (by decide)
  have w1 := ProverAsm.Bus.X64.wordAt_of_usizeAt hc1
  have w2 := ProverAsm.Bus.X64.wordAt_of_usizeAt hc2
  have keep : ∀ {o v : Nat}, o + 8 ≤ 64 → WordAt m0.dmem (off a.config o) 8 v → WordAt m.dmem (off a.config o) 8 v := fun {o v} ho hv ↦
    hv.of_agree fun j hj ↦ arg_keep hE hk hr (hv.1 j hj) (inRange_off (inRange_lt' hj) ho)
  have k1 := keep (o := 48) (by decide) w1
  have k2 := keep (o := 56) (by decide) w2
  have e56 : off a.config 48 + BitVec.ofNat 64 8 = off a.config 56 := by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e0 : ∀ p : BitVec 64, p + BitVec.ofNat 64 0 = p := fun p ↦ BitVec.add_zero p
  refine ⟨⟨fun r hr ↦ ?_, fun r hr q hq ↦ ?_, ?_⟩, by rw [e0]; exact k1, by rw [e56]; exact k2, by rw [e0]; exact hqw⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨fun j hj ↦ ?_, by unfold NoWrap; show (off a.config 48).toNat + 16 ≤ _; omega, show 0 < 16 by decide⟩
      have hj : j < 16 := hj
      by_cases h8 : j < 8
      · exact k1.1 j h8
      · have := k2.1 (j - 8) (by omega)
        rwa [← e56, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
    · exact ⟨hqw.1, hnw, show 0 < 8 by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Fragment.not_scratchRet_of_offStack hrt.1 (hreg.1 _ hr').1 (hin hq)
    · exact (hoff q hq).1
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    have hpw : ([(a.config, 64), (a.configBufs.queries, 8 * a.levels.length)] : List (BitVec 64 × Nat)).Sublist (a.regions ++ a.owned ++ a.psBufs.blocks) := by
      rw [List.append_assoc]
      refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      unfold RecArgs.regions ProverAsm.Statement.Whir.ConfigBufs.regions
      exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ .slnil))))))))
    have := (List.pairwise_cons.mp (hreg.2.sublist hpw)).1 _ (List.mem_singleton_self _)
    unfold Apart at this ⊢
    simp only at this ⊢
    omega

/-- The values of the template after `grind`. -/
@[expose] def valsD (a : RecArgs) (m0 : MachineData) (i : Nat) (level : Whir.Level) : Nat → BitVec 64 :=
  ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.configBufs.queries, BitVec.ofNat 64 a.levels.length, BitVec.ofNat 64 level.queries, off a.config 48, off a.configBufs.queries (8 * i)]

omit [Host] in
theorem wideD [Kraken.Labels] : WideAt m0 recFrame (cfgRegions a i) cD (valsD a m0 i level) := rfl

omit [Host] in
/-- The address of the last level's number of queries, as the code forms it from the number of levels. -/
theorem query_alias (q : BitVec 64) {n i : Nat} (h : i + 1 = n) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 q (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 18446744073709551608) = off q (8 * i) + BitVec.ofInt 64 0 := by
  subst h
  simp only [BinOp.apply, low_W64, ext_W64, off]
  rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 ((i + 1) * 8 + 18446744073709551608) = BitVec.ofNat 64 (8 * i) from by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega]

/-- **From `grind`'s return**: the exit where AL is one, and else the call of the sampler. -/
theorem walk_last (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hl : a.levels[i]? = some level) (hlast : i + 1 = a.levels.length) (hq : level.queries < 2 ^ 64) (hlen : a.levels.length < 2 ^ 32)
    (h : LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own [] sp pf st.data) (hpc : st.pc = Host.addrOf (k + 7698)) {v : BitVec 8} (hv : (reg st.data .rax).setWidth 8 = v) (hr : Reaches s0 st)
    (exit : v ≠ 0 → ∀ st', Leaf.Holds (cD.envAt k (valsD a m0 i level) st.data) k ⟨[], wD.S0, .at 8212⟩ st' → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (call : v = 0 → ∀ st', Leaf.Holds (cD.envAt k (valsD a m0 i level) st.data) k ⟨[], wD.S2, .call sampleQueriesSym 7712⟩ st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  obtain ⟨lines, hk0⟩ := h.base.kept
  obtain ⟨hEx, c1, c2, c3⟩ := config_regions hE hk0 hl
  have b0 : (cD.envAt k (valsD a m0 i level) st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have b1 : (cD.envAt k (valsD a m0 i level) st.data).base 1 = off a.config 48 := rfl
  have b2 : (cD.envAt k (valsD a m0 i level) st.data).base 2 = off a.configBufs.queries (8 * i) := rfl
  have nat : ∀ {d : DataMem} {p : BitVec 64} {n : Nat}, n < 2 ^ 64 → WordAt d p 8 n → WordAt d p 8 (BitVec.ofNat 64 n).toNat := fun hn h ↦ by
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have fx : ∀ {o n : Nat}, (o, n) ∈ recFixed a → FrWord m0 o n st.data := fun hm ↦ by
    have := h.base.fixed.words _ hm
    rw [hk0.rsp] at this
    exact this
  refine wide_walk H hk0 hS hp wD (wideD (level := level)) hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun st' hl' hr' ↦ ?_, fun st' hl' _ ↦ ?_, fun st' hl' hr' ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine hk0.rsp.trans ((wide_ptr (wideD (level := level)) 0).trans ?_).symm
    simp [slot]
  · simp only [cD, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      have e : (Sym.ptr 1 (-48)).eval (cD.envAt k (valsD a m0 i level) st.data) = a.config := by
        show (cD.envAt k (valsD a m0 i level) st.data).base 1 + BitVec.ofInt 64 (-48) = _
        rw [b1, off, BitVec.add_assoc, show BitVec.ofNat 64 48 + BitVec.ofInt 64 (-48) = 0#64 from by decide, BitVec.add_zero]
      rw [b0, e]
      exact (slot_at m0 recFrame 2072).symm ▸ fx (o := 2072) (by simp [recFixed])
    · exact ⟨rfl, c1⟩
    · exact ⟨rfl, nat (by omega) c2⟩
    · refine ⟨rfl, ?_⟩
      rw [b0]
      exact (slot_at m0 recFrame 928).symm ▸ nat (by omega) (fx (o := 928) (by simp [recFixed]))
    · exact ⟨rfl, nat hq c3⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact query_alias a.configBufs.queries hlast
  · refine exit ?_ st' ⟨hl'.1, trivial, hl'.2.2⟩ hr'
    have := al_cond (env := cD.envAt k (valsD a m0 i level) st.data) (b := true) hl'.2.1.1 hv
    simpa using this.symm
  · -- the level is one of the levels
    exfalso
    have hn : (BitVec.ofNat 64 a.levels.length).toNat = a.levels.length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : (reg st.data .r12).ult (BitVec.ofNat 64 a.levels.length) = true := by
      rw [BitVec.ult, decide_eq_true_eq, h.r12, hn]
      omega
    have hc : (!(low .W64 (reg st.data .r12)).ult (low .W64 (BitVec.ofNat 64 a.levels.length))) = true := hl'.2.1.1
    rw [low_W64, low_W64, hlt] at hc
    cases hc
  · refine call ?_ st' ⟨hl'.1, trivial, hl'.2.2⟩ hr'
    have := al_cond (env := cD.envAt k (valsD a m0 i level) st.data) (b := false) hl'.2.1.2.1 hv
    simpa using this.symm

/-- **No nonce at the last level**: the code comes to directive 8212 with BPL one. -/
theorem last_exit (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hl : a.levels[i]? = some level) (hlast : i + 1 = a.levels.length) (hq : level.queries < 2 ^ 64) (hlen : a.levels.length < 2 ^ 32) (hi : i ≠ 0) (h1 : 1 ≤ level.logInvRate)
    (h : Ground' rt S σ T pool wp tb cell sc a m0 i level before s sp pf st.data) (hpc : st.pc = Host.addrOf (k + 7698)) (hv : (reg st.data .rax).setWidth 8 = 1) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 8212) → (reg st'.data .rbp).setWidth 8 = 1 → FrWord m0 400 2 st'.data → (∃ σ' own, LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own [] sp pf st'.data) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨⟨σ', own, hP⟩, -, -, hsp⟩ := h
  refine walk_last (R := R) hp hS hE hI htb hl hlast hq hlen hP hpc hv hr (fun _ st' hl' hr' ↦ ?_) fun h ↦ absurd h (by decide)
  obtain ⟨lines, hk0⟩ := hP.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := hP.base.transcript
  obtain ⟨hEx, -⟩ := config_regions hE hk0 hl
  obtain ⟨o1, o2, o3, o4, -⟩ := wD_ok
  obtain ⟨hk1, hf1, hx1⟩ := wide_leaf (f' := recFrame) (o := 8) (lim := []) H hAr hk0 (by omega) hS (wideD (level := level)) hEx hl' o2 (by omega) o1 (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hs1, hps1⟩ := off_step H hk0 (fun q hq ↦ hx1 q hq fun _ h ↦ absurd h List.not_mem_nil) hbl hps
  refine cont st' hl'.2.2 ?_ (hf1.frWord hsp (by decide) (by decide)) ⟨σ', own, hP.step hi h1 ⟨lines, hk1⟩ hf1 (by decide) hs1 (fun _ h ↦ h) (fun _ h _ ↦ h) ⟨pb, hps1, hbl, hnd, hA⟩ fun r hr ↦ leaf_reg hl' (keepsR o4 hr)⟩ hr'
  rw [show reg st'.data .rbp = _ from leaf_reg hl' o3]
  exact merge_one _

/-- **The last level's queries**: from `grind`'s return with a nonce to the sampler's return. -/
theorem last_sample (hp : Placed recCode k) (hSa : CallSpec rt N) (hn : N + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hl : a.levels[i]? = some level) (hlast : i + 1 = a.levels.length) (hq0 : 0 < level.queries) (hq : level.queries < 2 ^ 58) (hlen : a.levels.length < 2 ^ 32) (hi : i ≠ 0)
    (h1 : 1 ≤ level.logInvRate) (hD : s.mu + level.logInvRate < 64) (h : Ground' rt S σ T pool wp tb cell sc a m0 i level before s sp pf st.data) (hpc : st.pc = Host.addrOf (k + 7698))
    (hv : (reg st.data .rax).setWidth 8 = 0) (hr : Reaches s0 st)
    (cont : ∀ st' σ1 own1 qs sp1 ptr, driveSS (ProverAsm.Model.Whir.Recursive.sampleQueriesOrdered (2 ^ (s.mu + level.logInvRate)) level.queries) sp pf = some (qs, sp1, pf) → qs.length = level.queries →
      st'.pc = Host.addrOf (k + 7712) → reg st'.data .rbx = a.ps → LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ1 own1 [ptr] sp1 pf st'.data →
      VecUsizesAt st'.data.dmem (fr m0 136) ptr qs → Held own1 ptr (8 * qs.length) → FrWord m0 400 2 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨⟨σ', own, hP⟩, h13, hbx, hspan⟩ := h
  refine walk_last (R := R) hp hS hE hI htb hl hlast (by omega) hlen hP hpc hv hr (fun h ↦ absurd rfl h) fun _ st1 hl1 hr1 ↦ ?_
  obtain ⟨lines, hk0⟩ := hP.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := hP.base.transcript
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnd).2.1
  obtain ⟨hEx, -⟩ := config_regions hE hk0 hl
  obtain ⟨-, -, -, -, o1, o2, o3, o4, o5, o6, o7⟩ := wD_ok
  obtain ⟨hk1, hf1, hx1⟩ := wide_leaf (f' := recFrame + 8) (o := 0) (lim := limC) H hAr hk0 (by omega) hS (wideD (level := level)) hEx hl1 o2 (by omega) o1
    (fun p hp' ↦ .inl (by obtain rfl := List.mem_singleton.mp hp'; exact ⟨rfl, by show 8 + 40 ≤ recFrame; omega⟩))
  obtain ⟨hs1, hps1⟩ := off_step H hk0 (fun q hq ↦ hx1 q hq fun p hp' i r h0 ↦ absurd h0 (by obtain rfl := List.mem_singleton.mp hp'; exact (Nat.succ_ne_zero i).symm)) hbl hps
  have hdi : reg st1.data .rdi = slot m0 recFrame 136 := (leaf_reg hl1 o3).trans (wide_ptr (wideD (level := level)) 136)
  have hsi : reg st1.data .rsi = a.ps := (leaf_reg hl1 o4).trans hbx
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (2 ^ (s.mu + level.logInvRate)) := by
    rw [show reg st1.data .rdx = reg st.data .r13 from leaf_reg hl1 o5, ← h13, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcx : (reg st1.data .rcx).toNat = level.queries := by
    rw [show reg st1.data .rcx = BitVec.ofNat 64 level.queries from leaf_reg hl1 o6, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine call_step (abort_stop (hSa σ' sp pf s.ps.openings (heapOf pb) (s.mu + level.logInvRate))) hl1.2.2.1
    (sampler_pre hE hI htb hk1 (by omega) (by decide) hn (by omega) hps1 hbl hnb hdi hsi hdx (by omega) hD hcx hq0 (by omega)) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ stop _ (rec_sub sample_mem hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  obtain ⟨σ2, qs, sp1, ptr, d1, d2, hk2, hf2, hs2, hsv, hps2, hvq⟩ := sampler_back (f' := recFrame) H hAr hk1 (by omega) hn (by omega) hps1 hdi hsi hcx hq0 hq2 (rsp_back hk1.rsp hsp2)
  obtain ⟨n1, n2⟩ := names_add hnd hA hbl hk2.own hk2.la
  have hreg : ∀ r ∈ [Reg64.r12, .r14, .rbx], reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    exact (hsv r hc).trans (leaf_reg hl1 (keepsR o7 hr))
  exact cont st2 σ2 _ qs sp1 ptr d1 d2 hpc2 ((hreg .rbx (by simp)).trans hbx)
    (hP.step hi h1 ⟨lines, hk2⟩ (hf1.trans hf2) (by decide) (hs1.trans hs2) (fun b hb ↦ List.mem_cons_of_mem _ hb) (fun _ h _ ↦ h)
      ⟨pb, hps2, fun b hb ↦ List.mem_cons_of_mem _ (hbl b hb), n1, n2⟩ fun r hr ↦ hreg r (List.mem_append_left [Reg64.rbx] hr))
    hvq (.inr ⟨(ptr, 8 * level.queries), List.mem_cons_self, rfl, by rw [d2]⟩) ((hf1.trans hf2).frWord hspan (by decide) (by decide)) hr2

end

end

end ProverAsm.Whir.Rec.Last
