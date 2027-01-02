module

public import ProverAsm.Whir.Rec.Zero.EntrySizes
import all ProverAsm.Whir.Rec.Zero.EntryWalks
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Whir.Rec.Weights.GlueChunks
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Heavy

/-!
# The recursive prover's entry: the threads' share (x86-64)

`enter_share`: from directive 115 to 167. The last three checks of the sizes do not fail; then 8 tasks for each thread are divided by the number of lanes.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (add_nat sub_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The words that the third part leaves. -/
def words167 (a : RecArgs) : List (Nat × Nat) :=
  [(88, a.nTerms), (136, 2 ^ (a.μ - 6 - 10)), (216, 6), (256, 10), (336, 2 ^ (a.μ - 6)), (368, a.nLanes), (376, a.nTerms), (464, a.nLanes), (736, 64)]

/-- The ranges that it writes. -/
def limC : List (Nat × Nat × Nat) := [(0, 96, 104), (0, 144, 152), (0, 224, 232), (0, 264, 272), (0, 344, 352), (0, 376, 392), (0, 472, 480), (0, 744, 752)]

/-- The words and the registers that a leaf of the walk must have. -/
def nlS : Sym := .bin .shr .W64 (.var 26) (.var 21)
def logS : Sym := .bin .and .W32 (.bin .sub .W32 (.var 21) (.var 22)) (.lit 63)
def wantC : List (Nat × Sym) :=
  [(88, .var 19), (136, .bin .shl .W64 (.lit 1) logS), (216, .lit 6), (256, .var 22), (336, .var 25), (368, .var 20), (376, .var 19), (464, nlS), (736, .lit 64)]
def okC (S0 : SState) : Bool :=
  writesWithin S0 limC && S0.reg .rsp == some (.ptr 0 (8 : Nat)) && wantC.all (fun x ↦ hasWord atC S0 0 (x.1 + 8) x.2) && S0.reg .rcx == some (.bin .add .W64 nlS (.ite (.cmp .ult .W64 nlS (.lit 1)) (.lit 1) (.lit 0))) &&
    S0.reg .rdx == some (.lit 0) && S0.reg .rsi == some (.var 26) && S0.reg .rbx == some logS && S0.reg .r13 == some (.bin .shl .W64 (.lit 1) logS) && S0.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.var 24) (.var 23)) (.lit 3)) &&
      [Reg64.r12, .r14, .rbp].all fun r ↦ S0.reg r == some (.reg r)

/-- **Directive 167**, `m1` the state at directive 58, for `T` threads. -/
structure At167 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 m1 m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem (own0 a m0) recFrame σ sc.lines (own0 a m0) (frOf limB ++ frOf limC) m
  words : Ws m0 (words115 a m0 ++ words167 a) m
  rax : reg m .rax = BitVec.ofNat 64 (8 * T / a.nLanes)
  rdx : reg m .rdx = BitVec.ofNat 64 (8 * T % a.nLanes)
  rsi : reg m .rsi = BitVec.ofNat 64 a.stack.length
  rbx : reg m .rbx = BitVec.ofNat 64 (a.μ - 6 - 10)
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ (a.μ - 6 - 10))
  keep : ∀ r ∈ [Reg64.r12, .r14, .rbp], reg m r = reg m1 r

end

public section

/-- The words of the second part are in the frame, off what the later parts write. -/
theorem words115_ok (a : RecArgs) (m0 : MachineData) {L : List (Nat × Nat)} (h1 : ([48, 72, 96, 184, 208, 280, 560].all fun o ↦ clear L o) = true) (h2 : clear L 3136 136 = true) : ∀ w ∈ words115 a m0, clear L w.1 = true ∧ w.1 + 8 ≤ frN := fun x hx ↦ by
  rcases List.mem_append.mp hx with hx | hx
  · have h9 : x.1 ∈ [48, 72, 96, 184, 208, 280, 560] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine ⟨List.all_eq_true.mp h1 _ h9, ?_⟩
    have h10 : x.1 ≤ 560 := (show ∀ o ∈ [48, 72, 96, 184, 208, 280, 560], o ≤ 560 by decide) _ h9
    show x.1 + 8 ≤ 7816 + 8 + 8
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    refine ⟨List.all_eq_true.mpr fun r hr ↦ ?_, by show 3136 + 8 * j + 8 ≤ 7816 + 8 + 8; omega⟩
    have h3 := List.all_eq_true.mp h2 r hr
    simp only [Bool.or_eq_true, Nat.ble_eq] at h3 ⊢
    omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop}

theorem enter_share (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a)
    (h1 : At58 rt S σ T pool wp tb cell sc a m0 m1) (h : At115 rt S σ T pool wp tb cell sc a m0 m1 st.data) (hpc : st.pc = Host.addrOf (k + 115)) (hr : Reaches s0 st)
    (cont : ∀ st', At167 rt S σ T pool wp tb cell sc a m0 m1 st'.data → st'.pc = Host.addrOf (k + 167) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hN := nums hE hB
  have hw := arg_words hE hN
  have hk := h.mid.kept
  obtain ⟨hmu0, hmu⟩ := hN.mu
  obtain ⟨hl1, hl2⟩ := hN.lanes
  obtain ⟨-, n2, n3, n4, n5⟩ := sizes_mu _ hmu hmu0
  obtain ⟨n6, -, -, n8⟩ := sizes_len _ hmu hmu0 _ hl2
  have hpow : 2 ^ (a.μ - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow1 : 2 ^ (a.μ - 6 - 10) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow' : (2 : Nat) ^ 24 = 16777216 := rfl
  have hpow2 : (2 : Nat) ^ 14 = 16384 := rfl
  have hlen : a.stack.length < 2 ^ 31 := by rw [hN.len]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hl2 hpow (Nat.two_pow_pos _)) (by decide)
  have hA64 := hw.lenA.2
  have hrowsA := hN.rows
  have hnT : a.nTerms * a.nLanes ≤ a.B.a.size := by rw [hrowsA, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have hnT64 : a.nTerms < 2 ^ 64 := by omega
  have hT : T < 2 ^ 56 := hE.few.2.2
  obtain ⟨⟨perf, eff, t1, t2, t3, rfl, hT1⟩, -, -⟩ := topo_readOk H hAr hk
  let f : Nat → Nat := fun j ↦ match j with
    | 18 => a.B.a.size | 19 => a.nTerms | 20 => a.nLanes | 21 => a.μ - 6 | 22 => 10 | 23 => perf | 24 => eff | 25 => 2 ^ (a.μ - 6) | 26 => a.stack.length | _ => 0
  have wl : ∀ x, wordOf m0.dmem x 8 < 2 ^ 64 := fun x ↦ wordOf_lt _ _
  have cnl : nlS.eval (atC.envAt k (gPT m0 f) st.data) = BitVec.ofNat 64 a.nLanes := by
    show BinOp.apply .shr .W64 (BitVec.ofNat 64 a.stack.length) (BitVec.ofNat 64 (a.μ - 6)) = _
    rw [hN.len, n6]
  have clog : logS.eval (atC.envAt k (gPT m0 f) st.data) = BitVec.ofNat 64 (a.μ - 6 - 10) := n4
  have crcx : (Sym.bin .add .W64 nlS (.ite (.cmp .ult .W64 nlS (.lit 1)) (.lit 1) (.lit 0))).eval (atC.envAt k (gPT m0 f) st.data) = BitVec.ofNat 64 a.nLanes := by
    show BinOp.apply .add .W64 (nlS.eval _) (if CmpOp.apply .ult .W64 (nlS.eval _) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [cnl, ult_nat (by omega) (by decide), decide_eq_false (by omega), ite_eq_right (by decide), add_nat, Nat.add_zero]
  have crax : (Sym.bin .shl .W64 (.bin .add .W64 (.var 24) (.var 23)) (.lit 3)).eval (atC.envAt k (gPT m0 f) st.data) = BitVec.ofNat 64 (8 * (perf + eff)) := by
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 3) = _
    rw [add_nat, shl3 (by omega), Nat.add_comm]
  -- From either division's place to directive 167.
  have fin : Reads atC recFrame 8 S m0 st.data.dmem (gPT m0 f) [(addrOf topologyLabel, 20)] → ∀ {c : List (SBool × Bool)} {SQ : SState} {i : Nat} {w : Width} {s1 : MachineState}, (⟨c, SQ, .at i⟩ : Leaf).Holds (atC.envAt k (gPT m0 f) st.data) k s1 →
      okC SQ = true → Reaches s0 s1 → (w = .W64 ∨ w = .W32) → (8 * (perf + eff) < 2 ^ w.bits ∧ a.nLanes < 2 ^ w.bits) → recCode[i]? = some (divDir w .rcx) → (i = 162 ∨ i = 166) → Eventually (step1 Host.exe) R s1 := by
    intro hA c SQ i w s1 hl ho hr1 hwd ⟨b1, b2⟩ hi hi'
    simp only [okC, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩ := ho
    have M1 := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame) (o := 8) o2 (by omega) o1 (by decide)
    rw [List.nil_append] at M1
    have fw : ∀ {o : Nat} {v : Sym} {n : Nat}, (o, v) ∈ wantC → v.eval (atC.envAt k (gPT m0 f) st.data) = BitVec.ofNat 64 n → n < 2 ^ 64 → FrWord m0 o n s1.data := fun hm hv hn ↦ by
      have h4 := ro_fr hA hl (List.all_eq_true.mp o3 _ hm)
      rw [hv, nat64 hn] at h4
      exact h4
    have W1 : Ws m0 (words115 a m0 ++ words167 a) s1.data := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h9, h10⟩ := words115_ok a m0 (L := frOf limC) (by decide) (by decide) x hx
        exact M1.word (h.words x hx) h9 h10
      · simp only [words167, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact fw (v := .var 19) (by simp [wantC]) rfl hnT64
        · exact fw (v := .bin .shl .W64 (.lit 1) logS) (by simp [wantC]) ((congrArg (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)) clog).trans n5) (by omega)
        · exact fw (v := .lit 6) (by simp [wantC]) rfl (by decide)
        · exact fw (v := .var 22) (by simp [wantC]) rfl (by decide)
        · exact fw (v := .var 25) (by simp [wantC]) rfl (by omega)
        · exact fw (v := .var 20) (by simp [wantC]) rfl (by omega)
        · exact fw (v := .var 19) (by simp [wantC]) rfl hnT64
        · exact fw (v := nlS) (by simp [wantC]) cnl (by omega)
        · exact fw (v := .lit 64) (by simp [wantC]) rfl (by decide)
    have rg : ∀ (r : Reg64) {v : Sym}, SQ.reg r = some v → reg s1.data r = v.eval (atC.envAt k (gPT m0 f) st.data) := fun r v h ↦ hl.1.regs r v h
    have kr : ∀ r ∈ [Reg64.r12, .r14, .rbp], reg s1.data r = reg st.data r := fun r hr ↦ rg r (beq_iff_eq.mp (List.all_eq_true.mp o10 r hr))
    have rcx : reg s1.data .rcx = BitVec.ofNat 64 a.nLanes := (rg .rcx o4).trans crcx
    have rax : reg s1.data .rax = BitVec.ofNat 64 (8 * (perf + eff)) := (rg .rax o9).trans crax
    have lo : ∀ x, x < 2 ^ w.bits → (low w (BitVec.ofNat 64 x)).toNat = x := fun x hx ↦ by
      rcases hwd with rfl | rfl <;> simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at hx ⊢ <;> omega
    refine div_regs hp hwd.symm hi hl.2.2 (rg .rdx o5) (fun h0 ↦ ?_) hr1 fun s2 p2 e1 e2 e3 e4 e5 hr2 ↦ ?_
    · rw [rcx] at h0
      have := congrArg BitVec.toNat h0
      rw [lo _ b2, show (0 : BitVec w.bits).toNat = 0 by rcases hwd with rfl | rfl <;> rfl] at this
      omega
    have M2 := M1.still H (by omega) e1 e2 (e3 .rsp (by decide) (by decide))
    have M2' := h.mid.trans_keep M2
    have W2 : Ws m0 (words115 a m0 ++ words167 a) s2.data := fun x hx ↦ by unfold FrWord; rw [e1]; exact W1 x hx
    have A2 : At167 rt S σ (perf + eff) pool wp tb cell sc a m0 m1 s2.data := by
      refine ⟨M2', W2, by rw [e4, rax, rcx, (udiv_any hwd b1 b2).1], by rw [e5, rax, rcx, (udiv_any hwd b1 b2).2], (e3 .rsi (by decide) (by decide)).trans (rg .rsi o6), (e3 .rbx (by decide) (by decide)).trans ((rg .rbx o7).trans clog),
        (e3 .r13 (by decide) (by decide)).trans ((rg .r13 o8).trans ((congrArg (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)) clog).trans n5)), fun r hr ↦ (e3 r ?_ ?_).trans ((kr r hr).trans (h.keep r ?_))⟩
      · rintro rfl; simp at hr
      · rintro rfl; simp at hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp
    rcases hi' with rfl | rfl
    · -- The jump after the 64-bit division.
      have hE0 : Extra S m0 s2.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
      let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
      have hA2 : WideAt m0 recFrame [] atK g2 := rfl
      refine seg_walk H hS hp M2.kept wK hA2 hE0 p2 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
        (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
      obtain ⟨M3, -, rg3, -⟩ := seg_leaf H hAr hS M2.kept hA2 hE0 (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
      refine cont s3 ⟨by have := M2'.trans_keep M3; rwa [show frOf [] = [] from rfl, List.append_nil] at this, fun x hx ↦ M3.word (W2 x hx) rfl ?_, (rg3 .rax rfl).trans A2.rax, (rg3 .rdx rfl).trans A2.rdx, (rg3 .rsi rfl).trans A2.rsi, (rg3 .rbx rfl).trans A2.rbx,
        (rg3 .r13 rfl).trans A2.r13, fun r hr ↦ Eq.trans ?_ (A2.keep r hr)⟩ hl3.2.2 hr3
      · rcases List.mem_append.mp hx with hx | hx
        · exact (words115_ok a m0 (L := []) rfl rfl x hx).2
        · simp only [words167, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [rg3 .r12 rfl, rg3 .r14 rfl, rg3 .rbp rfl]
    · exact cont s2 A2 p2 hr2
  refine walkT H hAr hS hp hk (f := f) wC rfl (W0 := [fw 3264 (.var 22), fw 184 (.var 25), fw 16 (.var 26)]) rfl rfl rfl rfl rfl ⟨perf, eff, t1, t2, rfl, rfl⟩ hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) ⟨trivial, trivial, trivial, trivial, trivial⟩ hr
    fun hA ↦ ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atC, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have hk1 : ∀ r ∈ [Reg64.r9, .r10, .r13], reg st.data r = reg m1 r := fun r hr ↦ h.keep r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr h.rsi
    · exact .inr ((hk1 .r9 (by simp)).trans h1.r9)
    · exact .inr h.rcx
    · exact .inr h.rdx
    · exact .inr ((hk1 .r13 (by simp)).trans h1.r13)
    · exact .inr ((hk1 .r10 (by simp)).trans h1.r10)
    · exact .inr h.rbx
    · exact .inr h.r15
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · refine ⟨rfl, rfl, by decide, ?_⟩
      have := h.words (3264, wordOf m0.dmem (off a.basis 152) 8) (List.mem_append_right _ (List.mem_map.mpr ⟨16, by simp, rfl⟩))
      rwa [hw.low, hN.lowVars] at this
    · refine ⟨rfl, rfl, by decide, ?_⟩
      rw [show (Sym.var 25).eval (atC.envAt k (gPT m0 f) st.data) = BitVec.ofNat 64 (2 ^ (a.μ - 6)) from rfl, nat64 (by omega)]
      exact h.words (184, _) (by simp [words115])
    · refine ⟨rfl, rfl, by decide, ?_⟩
      rw [show (Sym.var 26).eval (atC.envAt k (gPT m0 f) st.data) = BitVec.ofNat 64 a.stack.length from rfl, nat64 (by omega)]
      exact h.mid.word (h1.words (16, _) (by simp [words58])) (by decide) (by decide)
  · exfalso
    have h2 : (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (BinOp.apply .mul .W64 (BitVec.ofNat 64 a.nTerms) (BitVec.ofNat 64 a.nLanes)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 a.B.a.size) (BinOp.apply .mul .W64 (BitVec.ofNat 64 a.nTerms) (BitVec.ofNat 64 a.nLanes)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BinOp.apply .mul .W64 (BitVec.ofNat 64 a.nTerms) (BitVec.ofNat 64 a.nLanes)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 a.B.a.size) (BinOp.apply .mul .W64 (BitVec.ofNat 64 a.nTerms) (BitVec.ofNat 64 a.nLanes)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0)) = true := hl.2.1.1
    rw [mul_nat, ult_nat hA64 (by omega), decide_eq_false (by omega), ite_eq_right (by decide), byte_zero] at h2
    exact absurd h2 (by decide)
  · exfalso
    have h2 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ (a.μ - 6))) (BitVec.ofNat 64 1152921504606846976)) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = true := hl.2.1.1
    rw [hN.len, n8] at h2
    exact absurd h2 (by decide)
  · -- Both numbers are small: the division has 32 bits.
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.bin .shl .W64 (.bin .add .W64 (.var 24) (.var 23)) (.lit 3)).eval (atC.envAt k (gPT m0 f) st.data))
      ((Sym.bin .add .W64 nlS (.ite (.cmp .ult .W64 nlS (.lit 1)) (.lit 1) (.lit 0))).eval (atC.envAt k (gPT m0 f) st.data))) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [crax, crcx, ProverAsm.Commit.X64.Absorb.eq_apply, decide_eq_true_eq] at h2
    exact fin hA (w := .W32) hl (by decide +kernel) hr1 (.inr rfl) (halves (by omega) (by omega) (BitVec.eq_of_toNat_eq h2)) (by rfl) (.inr rfl)
  · exact fin hA (w := .W64) hl (by decide +kernel) hr1 (.inl rfl) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ (by rfl) (.inl rfl)

end

#guard_axioms enter_share

end

end ProverAsm.Whir.Rec.Zero
