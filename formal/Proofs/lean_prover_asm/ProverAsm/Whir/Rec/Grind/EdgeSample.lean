module

public import ProverAsm.Whir.Rec.Grind.Piece
public import ProverAsm.Whir.Rec.Grind.Cuts
public import ProverAsm.Whir.Rec.Kit.Walk2
public import ProverAsm.Whir.Rec.Kit.Sampler
import ProverAsm.Heavy

/-!
# The call of `sample_queries_ordered` in a level that is not the last (3210 to 3221)

`edge_exit`: where the search found no nonce, the code goes to the no-nonce return, directive 7890, and changes nothing. `edge_sample`: where it found one, each run comes to the sampler's return, with the
level's queries, or ends at a refused allocation inside it.
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (VecUsizesAt)
open ProverAsm.Transcript.X64Tier.SampleQueries (CallSpec sampleQueriesSym)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

public section

theorem twoQ : TwoRegions cQ := ⟨rfl, rfl, rfl, by decide⟩

theorem sample_mem : sampleQueriesSym ∈ recCallees := callee_of_site 3220 (by decide +kernel) (by decide +kernel)

theorem keeps' {S : SState} {rs : List Reg64} (h : keepsRegs S rs = true) {r : Reg64} (hr : r ∈ rs) : S.reg r = some (.reg r) := by simpa using List.all_eq_true.mp h r hr

section
variable [Host] {rt : Runtime} {S N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {sp : Sponge} {pf : List UInt8} {s0 st : MachineState} {R : MachineState → Prop}

/-- The values of the template after `grind`. -/
def valsQ (a : RecArgs) (m0 : MachineData) (s : LevelState) (i : Nat) (level : Whir.Level) : Nat → BitVec 64 :=
  ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 i, BitVec.ofNat 64 a.levels.length, a.configBufs.queries, a.ps, BitVec.ofNat 64 (2 ^ (s.mu + level.logInvRate)), BitVec.ofNat 64 level.queries,
    off a.configBufs.queries (8 * i)]

omit [Host] in
theorem wordAt_nat {d : DataMem} {p : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : WordAt d p 8 n) : WordAt d p 8 (BitVec.ofNat 64 n).toNat := by
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **From `grind`'s return**: the exit where AL is one, and else the call of the sampler. -/
theorem walk_grind (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hl : a.levels[i]? = some level) (hnx : a.levels[i + 1]? = some next) (hq : level.queries < 2 ^ 64) (hlen : a.levels.length < 2 ^ 64) (hD : s.mu + level.logInvRate < 64)
    (hdom : FrWord m0 656 (2 ^ (s.mu + level.logInvRate)) st.data) (h : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [] sp pf st.data) (hpc : st.pc = Host.addrOf (k + 3210))
    {v : BitVec 8} (hv : (reg st.data .rax).setWidth 8 = v) (hr : Reaches s0 st)
    (exit : v ≠ 0 → ∀ st', wQ.S0.reg .rsp = some (.ptr 0 (8 : Nat)) → (Match (cQ.envAt k (valsQ a m0 s i level) st.data) wQ.S0 st'.data) → st'.pc = Host.addrOf (k + 7890) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st')
    (call : v = 0 → ∀ st', wQ.S2.reg .rsp = some (.ptr 0 (0 : Nat)) → (Match (cQ.envAt k (valsQ a m0 s i level) st.data) wQ.S2 st'.data) →
      st'.pc = Kraken.label! sampleQueriesSym → retOf st'.data = Host.addrOf (k + 3221) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') :
    (cQ.envAt k (valsQ a m0 s i level) st.data).WFRo ∧ Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines, hk0⟩ := h.base.kept
  obtain ⟨hi1, -⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨hi2, -⟩ := List.getElem?_eq_some_iff.mp hnx
  obtain ⟨hqw, hnw, hoff⟩ := queries_word hE hk0 hl
  have hwf : (cQ.envAt k (valsQ a m0 s i level) st.data).WFRo := frame2_wf H hAr hk0 hS rfl rfl (by decide) hqw.1 hnw hoff
  have b0 : (cQ.envAt k (valsQ a m0 s i level) st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have b1 : (cQ.envAt k (valsQ a m0 s i level) st.data).base 1 = off a.configBufs.queries (8 * i) := rfl
  have fw : ∀ {o n : Nat}, n < 2 ^ 64 → FrWord m0 o n st.data → WordAt st.data.dmem ((cQ.envAt k (valsQ a m0 s i level) st.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 (BitVec.ofNat 64 n).toNat := fun {o n} hn hw ↦ by
    rw [b0]
    exact (slot_at m0 recFrame o).symm ▸ wordAt_nat hn hw
  have fx : ∀ {o n : Nat}, (o, n) ∈ recFixed a → FrWord m0 o n st.data := fun hm ↦ by
    have := h.base.fixed.words _ hm
    rw [hk0.rsp] at this
    exact this
  refine ⟨hwf, walk2 twoQ hp wQ hpc hwf (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ ?_) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun st' hl' hr' ↦ ?_, fun st' hl' _ ↦ ?_, fun st' hl' hr' ↦ ?_, trivial⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine hk0.rsp.trans ((ptr_at (env := cQ.envAt k (valsQ a m0 s i level) st.data) rfl 0).trans ?_).symm
    simp [slot]
  · simp only [cQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fw (by omega) h.carry.index
    · exact fw hlen (fx (by simp [recFixed]))
    · have := fw (o := 2616) (BitVec.isLt a.configBufs.queries) (fx (by simp [recFixed]))
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · have := fw (o := 7824) (BitVec.isLt a.ps) (fx (by simp [recFixed]))
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact fw (Nat.pow_lt_pow_right (by decide) hD) hdom
    · rw [b1, show off a.configBufs.queries (8 * i) + BitVec.ofNat 64 0 = off a.configBufs.queries (8 * i) from BitVec.add_zero _]
      exact wordAt_nat hq hqw
  · obtain rfl := List.mem_singleton.mp hp'
    rw [b1]
    show a.configBufs.queries + BitVec.ofNat 64 i * 8#64 = a.configBufs.queries + BitVec.ofNat 64 (8 * i) + BitVec.ofInt 64 0
    rw [Nat.mul_comm, BitVec.ofNat_mul]
    simp
  · refine exit ?_ st' wQ_ok.2.1 hl'.1 hl'.2.2 hr'
    have := al_cond (env := cQ.envAt k (valsQ a m0 s i level) st.data) (b := true) hl'.2.1.1 hv
    simpa using this.symm
  · -- the level is one of the levels
    exfalso
    have hc := hl'.2.1.1
    have e1 : (Sym.var 18).eval (cQ.envAt k (valsQ a m0 s i level) st.data) = BitVec.ofNat 64 i := rfl
    have e2 : (Sym.var 19).eval (cQ.envAt k (valsQ a m0 s i level) st.data) = BitVec.ofNat 64 a.levels.length := rfl
    simp only [SBool.eval, e1, e2, CmpOp.apply, low_W64, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlen] at this
    omega
  · refine call ?_ st' wQ_ok.2.2.2.2.1 hl'.1 hl'.2.2.1 hl'.2.2.2 hr'
    have := al_cond (env := cQ.envAt k (valsQ a m0 s i level) st.data) (b := false) hl'.2.1.2.1 hv
    simpa using this.symm

/-- **No nonce**: the code comes to directive 7890 and writes nothing. -/
theorem edge_exit (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hl : a.levels[i]? = some level) (hnx : a.levels[i + 1]? = some next) (hq : level.queries < 2 ^ 64) (hlen : a.levels.length < 2 ^ 64) (hD : s.mu + level.logInvRate < 64)
    (hdom : FrWord m0 656 (2 ^ (s.mu + level.logInvRate)) st.data) (h : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [] sp pf st.data) (hpc : st.pc = Host.addrOf (k + 3210))
    (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate) (hv : (reg st.data .rax).setWidth 8 = 1) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 7890) → (reg st'.data .rax).setWidth 8 = 1 → Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [] sp pf st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines, hk0⟩ := h.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := h.base.transcript
  refine (walk_grind (R := R) hp hS hE hI htb hl hnx hq hlen hD hdom h hpc hv hr (fun _ st' hsp hm hpc' hr' ↦ ?_) fun h ↦ absurd h (by decide)).2
  have hwf : (cQ.envAt k (valsQ a m0 s i level) st.data).WFRo := by
    obtain ⟨hqw, hnw, hoff⟩ := queries_word hE hk0 hl
    exact frame2_wf H hAr hk0 hS rfl rfl (by decide) hqw.1 hnw hoff
  obtain ⟨hk1, hf1, hx1⟩ := leaf2 (f' := recFrame) (o := 8) (lim := []) (lf := ⟨[], wQ.S0, .at 7890⟩) H hAr hk0 (by omega) hS hwf rfl ⟨hm, trivial, hpc'⟩ hsp (by omega) wQ_ok.1 (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hs1, hps1⟩ := off_step H hk0 (fun q hq ↦ hx1 q hq fun _ h ↦ absurd h List.not_mem_nil) hbl hps
  have hregs := wQ_ok.2.2.1
  refine cont st' hpc' ?_ (h.step hE h1 h2 ⟨lines, hk1⟩ hf1 (by decide) hs1 (fun _ h ↦ h) (fun _ h _ ↦ h) ⟨pb, hps1, hbl, hnd, hA⟩ fun r hr ↦ hm.regs r _ (keeps' hregs (List.mem_append_left [Reg64.r14, Reg64.rax] hr))) hr'
  · rw [show reg st'.data .rax = reg st.data .rax from hm.regs .rax _ (keeps' hregs (by simp))]
    exact hv

/-- **The queries**: from `grind`'s return with a nonce to the sampler's return. -/
theorem edge_sample (hp : Placed recCode k) (hSa : CallSpec rt N) (hn : N + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hl : a.levels[i]? = some level) (hnx : a.levels[i + 1]? = some next) (hq0 : 0 < level.queries) (hq : level.queries < 2 ^ 58) (hlen : a.levels.length < 2 ^ 64)
    (hD0 : 0 < s.mu + level.logInvRate) (hD : s.mu + level.logInvRate < 64)
    (hdom : FrWord m0 656 (2 ^ (s.mu + level.logInvRate)) st.data) (h : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [] sp pf st.data) (hpc : st.pc = Host.addrOf (k + 3210))
    (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate) (hv : (reg st.data .rax).setWidth 8 = 0) (hr : Reaches s0 st)
    (cont : ∀ st' σ1 own1 qs sp1 ptr, driveSS (ProverAsm.Model.Whir.Recursive.sampleQueriesOrdered (2 ^ (s.mu + level.logInvRate)) level.queries) sp pf = some (qs, sp1, pf) → qs.length = level.queries →
      st'.pc = Host.addrOf (k + 3221) → reg st'.data .r14 = reg st.data .r14 → Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ1 own1 [ptr] sp1 pf st'.data →
      VecUsizesAt st'.data.dmem (fr m0 1856) ptr qs → Held own1 ptr (8 * qs.length) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨lines, hk0⟩ := h.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := h.base.transcript
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnd).2.1
  refine (walk_grind (R := R) hp hS hE hI htb hl hnx (by omega) hlen hD hdom h hpc hv hr (fun h ↦ absurd rfl h) fun _ st1 hsp hm hpc1 hret hr1 ↦ ?_).2
  have hwf : (cQ.envAt k (valsQ a m0 s i level) st.data).WFRo := by
    obtain ⟨hqw, hnw, hoff⟩ := queries_word hE hk0 hl
    exact frame2_wf H hAr hk0 hS rfl rfl (by decide) hqw.1 hnw hoff
  obtain ⟨-, -, -, o1, -, o3, o4, o5, o6, o7⟩ := wQ_ok
  obtain ⟨hk1, hf1, hx1⟩ := leaf2 (f' := recFrame + 8) (o := 0) (lim := limC) (lf := ⟨[], wQ.S2, .call sampleQueriesSym 3221⟩) H hAr hk0 (by omega) hS hwf rfl ⟨hm, trivial, hpc1, hret⟩ hsp (by omega) o1
    (fun p hp' ↦ .inl (by obtain rfl := List.mem_singleton.mp hp'; exact ⟨rfl, by show 8 + 40 ≤ recFrame; omega⟩))
  obtain ⟨hs1, hps1⟩ := off_step H hk0 (fun q hq ↦ hx1 q hq fun p hp' h0 ↦ absurd h0 (by obtain rfl := List.mem_singleton.mp hp'; decide)) hbl hps
  have hdi : reg st1.data .rdi = slot m0 recFrame 1856 := (hm.regs .rdi _ o3).trans (ptr_at (env := cQ.envAt k (valsQ a m0 s i level) st.data) rfl 1856)
  have hsi : reg st1.data .rsi = a.ps := hm.regs .rsi _ o4
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (2 ^ (s.mu + level.logInvRate)) := hm.regs .rdx _ o5
  have hcx : (reg st1.data .rcx).toNat = level.queries := by
    rw [show reg st1.data .rcx = BitVec.ofNat 64 level.queries from hm.regs .rcx _ o6, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine call_step (abort_stop (hSa σ' sp pf s.ps.openings (heapOf pb) (s.mu + level.logInvRate))) hpc1
    (sampler_pre hE hI htb hk1 (by omega) (by decide) hn (by omega) hps1 hbl hnb hdi hsi hdx hD0 hD hcx hq0 (by omega)) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ stop _ (rec_sub sample_mem hr1 hpc1 h1 h2)
  rw [hret] at hpc2
  obtain ⟨σ2, qs, sp1, ptr, d1, d2, hk2, hf2, hs2, hsv, hps2, hvq⟩ := sampler_back (f' := recFrame) H hAr hk1 (by omega) hn (by omega) hps1 hdi hsi hcx hq0 hq2 (rsp_back hk1.rsp hsp2)
  obtain ⟨n1, n2⟩ := names_add hnd hA hbl hk2.own hk2.la
  have hreg : ∀ r ∈ [Reg64.r13, .r12, .rbx, .r15, .r14], reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv r hc).trans (hm.regs r _ (keeps' o7 hr))
  exact cont st2 σ2 _ qs sp1 ptr d1 d2 hpc2 (hreg .r14 (by simp))
    (h.step hE h1 h2 ⟨lines, hk2⟩ (hf1.trans hf2) (by decide) (hs1.trans hs2) (fun b hb ↦ List.mem_cons_of_mem _ hb) (fun _ h _ ↦ h)
      ⟨pb, hps2, fun b hb ↦ List.mem_cons_of_mem _ (hbl b hb), n1, n2⟩ fun r hr ↦ hreg r (List.mem_append_left [Reg64.r14] hr))
    hvq (.inr ⟨(ptr, 8 * level.queries), List.mem_cons_self, rfl, by rw [d2]⟩) hr2

end

end

end ProverAsm.Whir.Rec.Grind
