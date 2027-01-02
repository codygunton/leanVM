module

public import ProverAsm.Whir.Rec.Zero.Entry
import all ProverAsm.Whir.Rec.Zero.EntryWalks
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Whir.Rec.Weights.GlueChunks
import ProverAsm.Heavy

/-!
# The recursive prover's entry: the length of `A` (x86-64)

`enter_sizes`: from directive 58 to 115. The code copies the basis's terms to the frame, checks the lanes' variables and divides the length of `A` by the number of the terms: no check fails, and the rest is 0.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (add_nat sub_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The words of the terms, moved to word 3136 of the frame. -/
def movedWords (a : RecArgs) (m0 : MachineData) : List (Nat × Nat) := (List.range 17).map fun j ↦ (3136 + 8 * j, wordOf m0.dmem (off a.basis (24 + 8 * j)) 8)

/-- The words that the second part leaves. -/
def words115 (a : RecArgs) (m0 : MachineData) : List (Nat × Nat) :=
  [(48, a.stackBuf.toNat), (72, wordOf m0.dmem a.data 8), (96, a.B.a.size), (184, 2 ^ (a.μ - 6)), (208, wordOf m0.dmem (off a.basis 8) 8), (280, wordOf m0.dmem a.basis 8), (560, wordOf m0.dmem a.stackVec 8)] ++ movedWords a m0

/-- The ranges that it writes. -/
def limB : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 80, 88), (0, 104, 112), (0, 192, 200), (0, 216, 224), (0, 288, 296), (0, 568, 576), (0, 616, 624), (0, 1176, 1184), (0, 3144, 3280)]

/-- The words and the registers that a leaf of the walk must have. -/
def wantB : List (Nat × Sym) :=
  [(48, .var 26), (72, .var 24), (96, .var 32), (184, .bin .shl .W64 (.lit 1) (.var 22)), (208, .var 31), (280, .var 30), (560, .var 25)] ++ (List.range 17).map fun j ↦ (3136 + 8 * j, .var (33 + j))
def termsB : Sym := .bin .add .W64 (.var 38) (.bin .shl .W64 (.bin .add .W64 (.var 44) (.bin .mul .W64 (.var 44) (.lit 2))) (.lit 6))
def okB (S0 : SState) : Bool :=
  writesWithin S0 limB && S0.reg .rsp == some (.ptr 0 (8 : Nat)) && wantB.all (fun x ↦ hasWord atB S0 0 (x.1 + 8) x.2) && S0.reg .rcx == some (.var 32) && S0.reg .rdx == some (.lit 0) && S0.reg .rsi == some termsB &&
    S0.reg .rbx == some (.var 48) && S0.reg .r15 == some (.bin .and .W32 (.un .trunc .W32 (.var 48)) (.lit 63)) && S0.reg .r9 == some (.var 23) &&
      [Reg64.r10, .r12, .r13, .r14, .rbp].all fun r ↦ S0.reg r == some (.reg r)

/-- **Directive 115**: `m1` is the state at directive 58. -/
structure At115 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 m1 m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem (own0 a m0) recFrame σ sc.lines (own0 a m0) (frOf limB) m
  words : Ws m0 (words115 a m0) m
  rcx : reg m .rcx = BitVec.ofNat 64 a.B.a.size
  rdx : reg m .rdx = BitVec.ofNat 64 0
  rsi : reg m .rsi = BitVec.ofNat 64 a.nTerms
  rbx : reg m .rbx = BitVec.ofNat 64 (a.μ - 6)
  r15 : reg m .r15 = BitVec.ofNat 64 (a.μ - 6)
  keep : ∀ r ∈ [Reg64.r9, .r10, .r12, .r13, .r14, .rbp], reg m r = reg m1 r

end

/-- The values of the ghosts at directive 58. -/
@[expose] public def valsB (a : RecArgs) (m0 : MachineData) : List (BitVec 64) :=
  [a.stackVec, a.basis, a.data, BitVec.ofNat 64 a.stack.length, BitVec.ofNat 64 (a.μ - 6), BitVec.ofNat 64 a.nLanes, BitVec.ofNat 64 (wordOf m0.dmem a.data 8), BitVec.ofNat 64 (wordOf m0.dmem a.stackVec 8), a.stackBuf, 0, 0, 0] ++
    (List.range 20).map fun j ↦ BitVec.ofNat 64 (wordOf m0.dmem (off a.basis (8 * j)) 8)

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop}

theorem enter_sizes (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a)
    (h : At58 rt S σ T pool wp tb cell sc a m0 st.data) (hpc : st.pc = Host.addrOf (k + 58)) (hr : Reaches s0 st)
    (cont : ∀ st', At115 rt S σ T pool wp tb cell sc a m0 st.data st'.data → st'.pc = Host.addrOf (k + 115) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hN := nums hE hB
  have hw := arg_words hE hN
  have hk := h.kept
  obtain ⟨hmu0, hmu⟩ := hN.mu
  obtain ⟨hl1, hl2⟩ := hN.lanes
  have hL : 0 < a.levels.length := by obtain ⟨q, rest, hh⟩ := hN.head; rw [hh]; exact Nat.succ_pos _
  obtain ⟨-, n2, n3, -⟩ := sizes_mu _ hmu hmu0
  obtain ⟨-, -, n7, -⟩ := sizes_len _ hmu hmu0 _ hl2
  have hpow : 2 ^ (a.μ - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow' : (2 : Nat) ^ 24 = 16777216 := rfl
  have hnt : a.nTerms = a.B.terms.ranges.length + 192 := hN.terms
  have hfew := hN.few
  have hA64 := hw.lenA.2
  have hrowsA := hN.rows
  have e8 := hw.ranges
  have e14 := hw.rings
  have e18 := hw.lane
  have e2 := hw.lenA.1
  have p0 : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := BitVec.add_zero
  have hsub := argRegs_sub (a := a) hL
  have hmb := hw.basisMap
  have reg3 : ∀ r ∈ [(a.stackVec, 24), (a.basis, 160), (a.data, 168)], ReadOk S 8 m0 st.data.dmem r ∧ ∀ {o v : Nat}, o + 8 ≤ r.2 → WordAt m0.dmem (off r.1 o) 8 v → WordAt st.data.dmem (off r.1 o) 8 v := fun r hr ↦ by
    have h6 : r ∈ argRegs a ∧ 0 < r.2 ∧ Mapped m0.dmem r.1 r.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨by simp [argRegs], Nat.succ_pos _, hw.stack⟩
      · exact ⟨by simp [argRegs], Nat.succ_pos _, hmb⟩
      · exact ⟨by simp [argRegs], Nat.succ_pos _, hE.dataMap⟩
    obtain ⟨r', h1, h2, h3⟩ := hsub r h6.1
    exact (args_read hE h1 h2 h3 h6.2.1 h6.2.2).2 hk
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (valsB a m0)
  have hg : ∀ j < 20, g (30 + j) = BitVec.ofNat 64 (wordOf m0.dmem (off a.basis (8 * j)) 8) := fun j hj ↦ by
    show (if 30 + j = 17 then _ else if 30 + j < 100 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 30 + j - 18 = j + 12 by omega]
    simp [valsB, hj]
  have hA : Reads atB recFrame 8 S m0 st.data.dmem g [(a.stackVec, 24), (a.basis, 160), (a.data, 168)] := ⟨rfl, fun r hr ↦ (reg3 r hr).1,
    (args_apart hE hL).sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))), by decide⟩
  have c8 : g 38 = BitVec.ofNat 64 a.B.terms.ranges.length := (hg 8 (by decide)).trans (by rw [e8])
  have c14 : g 44 = BitVec.ofNat 64 1 := (hg 14 (by decide)).trans (by rw [e14, hN.rings])
  have c18 : g 48 = BitVec.ofNat 64 (a.μ - 6) := (hg 18 (by decide)).trans (by rw [e18, hN.laneVars])
  have c2 : g 32 = BitVec.ofNat 64 a.B.a.size := (hg 2 (by decide)).trans (by rw [e2])
  -- The number of the terms, as the code computes it.
  have hnT : BinOp.apply .add .W64 (g 38) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 44) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = BitVec.ofNat 64 a.nTerms := by
    rw [c8, c14, terms_num, hnt]
  -- From either division's place to directive 115.
  have fin : ∀ {c : List (SBool × Bool)} {SQ : SState} {i : Nat} {w : Width} {s1 : MachineState}, (⟨c, SQ, .at i⟩ : Leaf).Holds (atB.envAt k g st.data) k s1 → okB SQ = true → Reaches s0 s1 → reg s1.data .rax = BitVec.ofNat 64 a.B.a.size →
      (w = .W64 ∨ w = .W32) → (a.B.a.size < 2 ^ w.bits ∧ a.nTerms < 2 ^ w.bits) → recCode[i]? = some (divDir w .rsi) → (i = 109 ∨ i = 114) → Eventually (step1 Host.exe) R s1 := by
    intro c SQ i w s1 hl ho hr1 hax hwd ⟨b1, b2⟩ hi hi'
    simp only [okB, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩ := ho
    have M1 := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame) (o := 8) o2 (by omega) o1 (by decide)
    rw [List.nil_append] at M1
    have fw : ∀ {o : Nat} {v : Sym} {n : Nat}, (o, v) ∈ wantB → v.eval (atB.envAt k g st.data) = BitVec.ofNat 64 n → n < 2 ^ 64 → FrWord m0 o n s1.data := fun hm hv hn ↦ by
      have h4 := ro_fr hA hl (List.all_eq_true.mp o3 _ hm)
      rw [hv, nat64 hn] at h4
      exact h4
    have wl : ∀ x, wordOf m0.dmem x 8 < 2 ^ 64 := fun x ↦ wordOf_lt _ _
    have hmem : ∀ x ∈ wantB.take 7, x ∈ wantB := fun x h ↦ List.mem_of_mem_take h
    have W1 : Ws m0 (words115 a m0) s1.data := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ro_fr hA hl (List.all_eq_true.mp o3 (48, .var 26) (by simp [wantB]))
        · exact fw (v := .var 24) (by simp [wantB]) rfl (wl _)
        · exact fw (v := .var 32) (by simp [wantB]) c2 hA64
        · exact fw (v := .bin .shl .W64 (.lit 1) (.var 22)) (by simp [wantB]) n2 (by omega)
        · exact fw (v := .var 31) (by simp [wantB]) (hg 1 (by decide)) (wl _)
        · exact fw (v := .var 30) (by simp [wantB]) ((hg 0 (by decide)).trans (by rw [Nat.mul_zero, off_zero])) (wl _)
        · exact fw (v := .var 25) (by simp [wantB]) rfl (wl _)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj := List.mem_range.mp hj
        refine fw (v := .var (33 + j)) (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) ?_ (wl _)
        have := hg (3 + j) (by omega)
        rwa [show 30 + (3 + j) = 33 + j by omega, show 8 * (3 + j) = 24 + 8 * j by omega] at this
    have rg : ∀ (r : Reg64) {v : Sym}, SQ.reg r = some v → reg s1.data r = v.eval (atB.envAt k g st.data) := fun r v h ↦ hl.1.regs r v h
    have kr : ∀ r ∈ [Reg64.r10, .r12, .r13, .r14, .rbp], reg s1.data r = reg st.data r := fun r hr ↦ rg r (beq_iff_eq.mp (List.all_eq_true.mp o10 r hr))
    have rsi : reg s1.data .rsi = BitVec.ofNat 64 a.nTerms := (rg .rsi o6).trans hnT
    have lo : ∀ x, x < 2 ^ w.bits → (low w (BitVec.ofNat 64 x)).toNat = x := fun x hx ↦ by
      rcases hwd with rfl | rfl <;> simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at hx ⊢ <;> omega
    refine div_regs hp hwd.symm hi hl.2.2 (rg .rdx o5) (fun h0 ↦ ?_) hr1 fun s2 p2 e1 e2 e3 e4 e5 hr2 ↦ ?_
    · rw [rsi] at h0
      have := congrArg BitVec.toNat h0
      rw [lo _ b2, show (0 : BitVec w.bits).toNat = 0 by rcases hwd with rfl | rfl <;> rfl] at this
      omega
    have M2 := M1.still H (by have : recFrame = 7816 := rfl; omega) e1 e2 (e3 .rsp (by decide) (by decide))
    have W2 : Ws m0 (words115 a m0) s2.data := fun x hx ↦ by unfold FrWord; rw [e1]; exact W1 x hx
    have dx2 : reg s2.data .rdx = BitVec.ofNat 64 0 := by
      rw [e5, hax, rsi, (udiv_any hwd b1 b2).2, hrowsA, Nat.mul_mod_left]
    have A2 : At115 rt S σ T pool wp tb cell sc a m0 st.data s2.data := by
      refine ⟨M2, W2, (e3 .rcx (by decide) (by decide)).trans ((rg .rcx o4).trans c2), dx2, (e3 .rsi (by decide) (by decide)).trans rsi, (e3 .rbx (by decide) (by decide)).trans ((rg .rbx o7).trans c18), (e3 .r15 (by decide) (by decide)).trans ((rg .r15 o8).trans ?_),
        fun r hr ↦ ?_⟩
      · show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (g 48)) (BitVec.ofNat 64 63) = _
        rw [c18, n3]
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (e3 .r9 (by decide) (by decide)).trans ((rg .r9 o9).trans h.r9.symm)
        · refine (e3 r ?_ ?_).trans (kr r hr) <;> (rintro rfl; simp at hr)
    rcases hi' with rfl | rfl
    · -- The jump after the 64-bit division.
      have hE0 : Extra S m0 s2.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
      let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
      have hA2 : WideAt m0 recFrame [] atJ g2 := rfl
      refine seg_walk H hS hp M2.kept wJ hA2 hE0 p2 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
        (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
      obtain ⟨M3, -, rg3, -⟩ := seg_leaf H hAr hS M2.kept hA2 hE0 (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
      refine cont s3 ⟨by have := M2.trans_keep M3; rwa [show frOf [] = [] from rfl, List.append_nil] at this, fun x hx ↦ M3.word (W2 x hx) rfl ?_, (rg3 .rcx rfl).trans A2.rcx, (rg3 .rdx rfl).trans A2.rdx, (rg3 .rsi rfl).trans A2.rsi, (rg3 .rbx rfl).trans A2.rbx,
        (rg3 .r15 rfl).trans A2.r15, fun r hr ↦ Eq.trans ?_ (A2.keep r hr)⟩ hl3.2.2 hr3
      · rcases List.mem_append.mp hx with hx | hx
        · have h9 : x.1 ≤ 560 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
          show x.1 + 8 ≤ 7816 + 8 + 8
          omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
          have := List.mem_range.mp hj
          show 3136 + 8 * j + 8 ≤ 7816 + 8 + 8
          omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [rg3 .r9 rfl, rg3 .r10 rfl, rg3 .r12 rfl, rg3 .r13 rfl, rg3 .r14 rfl, rg3 .rbp rfl]
    · exact cont s2 A2 p2 hr2
  refine reg_walk H hAr hA hk hS hp wB hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) rfl rfl (fun p hp' ↦ by cases hp') rfl ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atB, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · refine hk.rsp.trans ((hA.eval_ptr (k := k) 0).trans ?_).symm
      simp [slot]
    · exact h.r15.trans (p0 _).symm
    · exact h.rbx.trans (p0 _).symm
    · exact h.r11
    · exact h.rsi
    · exact h.r9
  · have z0 : ∀ {d : DataMem} {x : BitVec 64} {v : Nat}, WordAt d x 8 v → WordAt d (off x 0) 8 v := fun h ↦ by rwa [off_zero]
    have ld := hN.len
    have hlen : a.stack.length < 2 ^ 64 := by rw [ld]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hl2 hpow (Nat.two_pow_pos _)) (by decide)
    rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl
      · refine ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩
        rw [show (Sym.ptr 3 0).eval (atB.envAt k g st.data) = a.data from p0 _]
        exact h.words (544, _) (by simp [words58])
      · exact ⟨rfl, .inl ⟨rfl, by decide, by rw [show (Sym.var 21).eval (atB.envAt k g st.data) = BitVec.ofNat 64 a.stack.length from rfl, nat64 hlen]; exact h.words (16, _) (by simp [words58])⟩⟩
      · exact ⟨rfl, .inr ((reg3 (a.data, 168) (by simp)).2 (o := 0) (by show 0 + 8 ≤ 168; decide) (z0 hw.tag))⟩
      · exact ⟨rfl, .inr ((reg3 (a.stackVec, 24) (by simp)).2 (o := 0) (by show 0 + 8 ≤ 24; decide) (z0 hw.cap))⟩
      · exact ⟨rfl, .inr ((reg3 (a.stackVec, 24) (by simp)).2 (o := 8) (by show 8 + 8 ≤ 24; decide) hw.buf)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
      have hj := List.mem_range.mp hj
      refine ⟨rfl, .inr ?_⟩
      rw [show (Sym.var (30 + j)).eval (atB.envAt k g st.data) = _ from hg j hj]
      exact (reg3 (a.basis, 160) (by simp)).2 (o := 8 * j) (by show 8 * j + 8 ≤ 160; omega) (hw.basis j hj)
  · exfalso
    have h1 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (a.μ - 6))) (BitVec.ofNat 64 18446744073709551615)))
      (BitVec.ofNat 64 0)) = true := hl.2.1.1
    rw [n2, hN.len, n7] at h1
    exact absurd h1 (by decide)
  · exfalso
    have h1 : (!CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (a.μ - 6))) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (g 48)) (BitVec.ofNat 64 63)))) = true := hl.2.1.1
    rw [c18, n3, ProverAsm.Commit.X64.Absorb.eq_apply, decide_eq_true rfl] at h1
    cases h1
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 38) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 44) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)))
      (BinOp.apply .add .W64 (g 38) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 44) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [hnT, and_self64, eq_nat (by omega) (by decide), decide_eq_true_eq] at h1
    omega
  all_goals have hh := hl.2.1.1
  · -- Both numbers are small: the division has 32 bits.
    have hh : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g 32) (BinOp.apply .add .W64 (g 38) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 44) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 6)))) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hh
    rw [hnT, c2, ProverAsm.Commit.X64.Absorb.eq_apply, decide_eq_true_eq] at hh
    obtain ⟨a1, a2⟩ := halves hA64 (by omega) (BitVec.eq_of_toNat_eq hh)
    have hax : reg s1.data .rax = BitVec.ofNat 64 a.B.a.size := (hl.1.regs .rax (.un .trunc .W32 (.var 32)) rfl).trans (by
      show UnOp.apply .trunc .W32 (g 32) = _
      rw [c2, trunc32 a1])
    exact fin (w := .W32) hl (by decide +kernel) hr1 hax (.inr rfl) ⟨a1, a2⟩ (by rfl) (.inr rfl)
  · have hax : reg s1.data .rax = BitVec.ofNat 64 a.B.a.size := (hl.1.regs .rax (.var 32) rfl).trans c2
    exact fin (w := .W64) hl (by decide +kernel) hr1 hax (.inl rfl) ⟨hA64, by show a.nTerms < 2 ^ 64; omega⟩ (by rfl) (.inl rfl)

end

#guard_axioms enter_sizes

end

end ProverAsm.Whir.Rec.Zero
