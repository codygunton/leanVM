module

public import ProverAsm.Bus.X64.Balance.Runs.PartKit
public import ProverAsm.Contract.Sort.Specs
import ProverAsm.Heavy

/-!
# The calls of `leaf::prove_balance`'s groups: `malloc`, `__rust_alloc`, a sort

Each from a state in the body whose RSP is 8 lower (`Body … 8`), by what the registers hold, to the state after the return. `SortReturns`: what a sort gives: it returns, and maps no byte of the hole.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open

/-- **A sort at `l` of the slice `xs` returns**, the slice sorted, and maps no byte of the hole. `X` is what it asks beside `SortPre`. -/
@[expose] public def SortReturns [Host] {α : Type} (l : Label) (rt : Runtime) (S : Nat) (At : DataMem → BitVec 64 → α → Prop) (sz n0 : Nat) (X : RtState → MachineData → Prop) (Sorted : List α → Prop) (xs : List α) : Prop :=
  ∀ σ, Spec (Kraken.label! l) (fun m ↦ SortPre rt S σ At sz n0 xs m ∧ X σ m) fun m m' ↦ SortPost rt S σ At sz Sorted xs m m' ∧ HoleKept m m'

/-- A leaf of the test of an allocation's answer, which is the ghost 18: a call of `handle_error` that returns to `ret`, or `i2` with the answer in RAX and the registers `ks` as they were. -/
@[expose] public def testLf (ret i2 : Nat) (ks : List Reg64) (lf : Leaf) : Bool :=
  (lf.stop == .call rawVecHandleErrorLabel ret && tested (.var 18) false lf && regIs lf .rdi (.lit 8)) || (lf.stop == .at i2 && still [] ks lf && tested (.var 18) true lf && regIs lf .rax (.var 18))

public section

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {Sr i n : Nat}

/-- What an allocation of `n` bytes gives: a refusal, whose exit is a named stop, or a new held block. -/
@[expose] def GotBlock (k : Nat) (c : Call) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (n : Nat) (s0 : MachineState) (σ'' : RtState) (st2 : MachineState) : Prop :=
  (reg st2.data .rax = 0 ∧ ∀ st', Reaches st2 st' → ProverAsm.Whir.Rec.Kit.RefusedAt st' → BalanceRefused k s0 st') ∨
    (reg st2.data .rax ≠ 0 ∧ (reg st2.data .rax).toNat % 8 = 0 ∧ Body c σ'' lines ((reg st2.data .rax, n) :: own) 0 st2.data)

omit [Host] in
private theorem rsp_back {m m' : MachineData} (h : rspOf m' = rspOf m + 8#64) (h' : rspOf m = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
  rw [h, h']
  generalize rspOf c.m0 = x
  bv_omega

/-- **A call of `malloc`**, the directive `i`. -/
theorem Body.malloc (hj : ∃ calls, leafJobAllocs calls) (hmal : MallocSpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines own 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! "malloc")
    (hret : retOf st.data = Host.addrOf (k + (i + 1))) (hi : (i, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length) (hdi : (reg st.data .rdi).toNat = n) (hn : 8 ≤ n) (hs : Reaches s0 st)
    (cont : ∀ σ'' st2, st2.pc = Host.addrOf (k + (i + 1)) → Body c σ'' lines own 0 st2.data ∨ reg st2.data .rax ≠ 0 → Stay c [] ((balancePs c.m0, 288) :: own) st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Reaches s0 st2 →
      GotBlock k c lines own n s0 σ'' st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  refine lib_step (hmal σ') hpc ⟨hb.call.rtPre hE.home (by decide) hS, by omega, hb.call.rule hE.home (by decide) (by omega)⟩ hs fun st2 p1 p2 p3 p4 p5 ↦ ?_
  obtain ⟨⟨σ'', hA2⟩, hdf⟩ := p3
  have hh := holeKept_trans hb.hole hA2.2.2
  rw [hdi] at hA2
  obtain ⟨q1, q2, q3, q4⟩ := alloc_back hE.home hE.args hb.call (by decide) hS hA2 hdf (rsp_back p2 hb.call.rsp)
  refine cont σ'' st2 (p1.trans hret) (q4.imp (fun q ↦ ⟨q.2.2, hh⟩) fun q ↦ q.1) ⟨q1, q2⟩ q3 p5 (q4.imp (fun ⟨r1, why, r2⟩ ↦ ⟨r1, fun st' r3 r4 ↦ ?_⟩) fun ⟨r1, r2, r3, r4⟩ ↦ ⟨r1, r2 3 (by decide) (by omega), r4, hh⟩)
  exact refused_lib hj hi rfl hs hpc hret p4 p1 p2 r1 r3 (r4.exit why)

/-- **A call of `__rust_alloc`** at the alignment 8, the directive `i`. -/
theorem Body.rustAlloc (hj : ∃ calls, leafJobAllocs calls) (hal : RustAllocSpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines own 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! rustAllocLabel)
    (hret : retOf st.data = Host.addrOf (k + (i + 1))) (hi : (i, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length) (hdi : (reg st.data .rdi).toNat = n) (hsi : (reg st.data .rsi).toNat = 8) (hn : 0 < n) (hs : Reaches s0 st)
    (cont : ∀ σ'' st2, st2.pc = Host.addrOf (k + (i + 1)) → Body c σ'' lines own 0 st2.data ∨ reg st2.data .rax ≠ 0 → Stay c [] ((balancePs c.m0, 288) :: own) st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Reaches s0 st2 →
      GotBlock k c lines own n s0 σ'' st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  refine lib_step (hal σ') hpc ⟨hb.call.rtPre hE.home (by decide) hS, by rw [hdi]; exact hn, ⟨3, hsi⟩, hb.call.rule hE.home (by decide) (by omega)⟩ hs fun st2 p1 p2 p3 p4 p5 ↦ ?_
  obtain ⟨⟨σ'', hA2⟩, hdf⟩ := p3
  have hh := holeKept_trans hb.hole hA2.2.2
  rw [hdi] at hA2
  obtain ⟨q1, q2, q3, q4⟩ := alloc_back hE.home hE.args hb.call (by decide) hS hA2 hdf (rsp_back p2 hb.call.rsp)
  refine cont σ'' st2 (p1.trans hret) (q4.imp (fun q ↦ ⟨q.2.2, hh⟩) fun q ↦ q.1) ⟨q1, q2⟩ q3 p5 (q4.imp (fun ⟨r1, why, r2⟩ ↦ ⟨r1, fun st' r3 r4 ↦ ?_⟩) fun ⟨r1, r2, r3, r4⟩ ↦ ⟨r1, ?_, r4, hh⟩)
  · exact refused_lib hj hi rfl hs hpc hret p4 p1 p2 r1 r3 (r4.exit why)
  · rw [hsi] at r2
    exact r2

/-- **The test of an allocation's answer**: a refusal ends the run, a block goes on. -/
theorem alloc_test {cs : List Nat} {i ret i2 : Nat} {ks : List Reg64} {σ2 : RtState} (hok : walkOk cs (levTmpl i [(.rax, .var 18)] [] ret) (testLf ret i2 ks) = true) (hE : AtEntry c) (hp : Placed balanceCode k) (hS : 2464 ≤ c.S)
    (hb : Body c σ2 lines own 0 st.data ∨ reg st.data .rax ≠ 0) (hg : GotBlock k c lines own n s0 σ2 st) (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i2) → reg st.data .rax ≠ 0 → (reg st.data .rax).toNat % 8 = 0 → Body c σ2 lines ((reg st.data .rax, n) :: own) 0 st2.data →
      Stay c [] ((balancePs c.m0, 288) :: (reg st.data .rax, n) :: own) st.data st2.data → (∀ r ∈ ks, reg st2.data r = reg st.data r) → reg st2.data .rax = reg st.data .rax → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have e18 : (Sym.var 18).eval ((levTmpl i [(.rax, .var 18)] [] ret).envAt k (pG c.m0 [reg st.data .rax]) st.data) = reg st.data .rax := var_eval
  rcases hg with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
  · have hb := hb.resolve_right fun h ↦ h g1
    have W := walkL (i := i) (ret := ret) (regs := [(.rax, .var 18)]) (words := []) (vs := [reg st.data .rax]) hE hp hS hb hpc ⟨e18.symm, trivial⟩ trivial
    refine W.go hok (.refl _) fun lf st2 hlf hl hs2 ↦ ?_
    simp only [testLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with ⟨⟨m1, m2⟩, m3⟩ | ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩
    · exact .done _ (hR st2 (g2 st2 hs2 (.inl ⟨(call_pc hl (beq_iff_eq.mp m1)).1, by rw [regIs_eval hl m3]; simp only [Sym.eval]; decide⟩)))
    · have h0 := tested_eval m3 hl.2.1
      rw [e18, g1] at h0
      exact absurd h0 (by decide)
  · have W := walkL (i := i) (ret := ret) (regs := [(.rax, .var 18)]) (words := []) (vs := [reg st.data .rax]) hE hp hS g3 hpc ⟨e18.symm, trivial⟩ trivial
    refine W.go hok hs fun lf st2 hlf hl hs2 ↦ ?_
    simp only [testLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with ⟨⟨m1, m2⟩, m3⟩ | ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩
    · have h0 := tested_eval m2 hl.2.1
      rw [e18] at h0
      exact absurd (by simpa using h0) g1
    · obtain ⟨b1, t1, r1⟩ := W.still hl m2 (by decide)
      exact cont st2 (at_pc hl (beq_iff_eq.mp m1)) g1 g2 b1 t1 r1 ((regIs_eval hl m4).trans e18) hs2

/-- **A call of a sort** on the first elements of the held block `b`: the other blocks stay, and the slice is a sorted permutation. -/
theorem Body.sorts {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz n0 : Nat} {Sorted : List α → Prop} {l : Label} {X : RtState → MachineData → Prop} {xs : List α} {b : BitVec 64 × Nat} (hsort : SortReturns l c.rt Sr At sz n0 X Sorted xs) (hX : X σ' st.data) (hE : AtEntry c)
    (hb : Body c σ' lines own 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! l) (hm : b ∈ own) (hdi : reg st.data .rdi = b.1) (hsi : (reg st.data .rsi).toNat = xs.length) (hx : ElemsAt At sz st.data.dmem b.1 xs)
    (h0 : n0 ≤ xs.length) (hpos : 0 < sz * xs.length) (hle : sz * xs.length ≤ b.2) (hs : Reaches s0 st)
    (cont : ∀ σ'' st2 ys, st2.pc = retOf st.data → Body c σ'' lines own 0 st2.data → (∀ keep : List (BitVec 64 × Nat), (∀ b' ∈ keep, b' ∈ own ∧ b' ≠ b) → Stay c [] ((balancePs c.m0, 288) :: keep) st.data st2.data) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → ElemsAt At sz st2.data.dmem b.1 ys → ys.Perm xs → Sorted ys → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  have f := hb.seen_own (n := Sr) hE hS hm hpos hle
  have hl := own_live hk hm
  have hsub : ∀ q, InRange b.1 (sz * xs.length) q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hle
  have hrule := hk.rule H (by decide) (by omega)
  refine lib_step (hsort σ') hpc ⟨⟨hk.rtPre H (by decide) hS, by rw [hdi]; exact hx, hsi, h0, by rw [hdi]; have := hl.2.2.2.2.2; omega, by have := hl.2.2.2.1; omega, ?_, hrule.2, hrule.1⟩, hX⟩ hs fun st2 p1 p2 p3 p4 p5 ↦ ?_
  · rw [hdi]
    refine ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨f.off, fun j hj ↦ f.own _ (inRange_lt' hj), f.got⟩
  obtain ⟨⟨σ'', ys, hrt, hlive, hown, q1, q2, q3, q4⟩, hh⟩ := p3
  rw [hdi] at hrt q1 hown
  have hmine : ∀ q, InRange b.1 (sz * xs.length) q → Mine c.S (balancePs c.m0) own c.m0 q := fun q hq ↦ .inr (.inr ⟨b, hm, hsub q hq⟩)
  refine cont σ'' st2 ys p1 (hb.rtCall (old := []) (new := []) hE (Sr := Sr) (by omega) hrt hh (rsp_back p2 hk.rsp) q4 (fun x ↦ by rw [hlive]; simp) (fun _ hx ↦ absurd hx List.not_mem_nil) hmine (fun q hq ho ↦ absurd ho (hown q hq))
    (fun _ h ↦ h.elim) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun x hx ↦ .inl ⟨hx, List.not_mem_nil⟩) (own_nodup hk)) (fun keep hkeep ↦ ⟨?_, ?_⟩) hrt.1.1 q1 q2 q3 p5
  · refine frSame_rt (L := []) H hE.args hk (by omega) hrt fun o ho hq ↦ ?_
    have hst := (slot_cases H hE.args (F := 2456) (by omega) ho).1
    exact ((hk.own_src hm (hsub _ hq)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim
  · exact ownSame_cons (ps_same_rt H hk (by decide) (by omega) hrt fun q hq hx ↦ hk.own_ps H hm (hsub q hx) hq) (ownSame_rt H hk (by decide) (by omega) hrt (fun x hx ↦ (hkeep x hx).1) fun x hx q hq hx' ↦
      (hkeep x hx).2 (own_eq hk (hkeep x hx).1 hm hq (hsub q hx')))

/-- **A full `Vec` at `272` grows** by a call of `do_reserve_and_handle` for one more: its elements are in the new buffer `ts'`. -/
theorem Body.growFull {size : Nat} {ts : BitVec 64 × Nat} {R' : List (BitVec 64 × Nat)} (hj : ∃ calls, leafJobAllocs calls) (hp : ∃ k', Placed ProverX64V3Clmul.Runtime.ReserveCore.code k') (hpf : ∃ k', Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k')
    (hmal : MallocSpec c.rt Sr) (hre : ReallocSpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines (vb size ts ++ R') 8 st.data) (hS : Sr + 2592 ≤ c.S) (hpc : st.pc = Kraken.label! RawVec.coreReserveSym)
    (hdi : reg st.data .rdi = bf c.m0 272) (hsi : (reg st.data .rsi).toNat = ts.2) (hdx : (reg st.data .rdx).toNat = 1) (hcx : (reg st.data .rcx).toNat = 8) (hr8 : (reg st.data .r8).toNat = size) (hsz : 1 < size)
    (h1 : FW c st.data 272 ts.2) (h2 : FW c st.data 280 ts.1.toNat) (hpos : 0 < ts.2) (hfit : size * (2 * ts.2 + 5) + 8 ≤ 2 ^ 63) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ σ'' (ts' : BitVec 64 × Nat) st2, st2.pc = retOf st.data → Body c σ'' lines (vb size ts' ++ R') 0 st2.data → Stay c [(272, 288)] ((balancePs c.m0, 288) :: R') st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      FW c st2.data 272 ts'.2 → FW c st2.data 280 ts'.1.toNat → ts.2 < ts'.2 → size * ts'.2 < 2 ^ 63 → ts'.1 ≠ 0 → ts'.1.toNat % 8 = 0 → Moved st.data.dmem st2.data.dmem ts.1 ts'.1 (size * ts.2) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨kr, hp⟩ := hp
  obtain ⟨kf, hpf⟩ := hpf
  let H : VecHdr := ⟨BitVec.ofNat 64 ts.2, ts.1⟩
  have hcap : H.cap.toNat = ts.2 := word_nat h1
  have hvb : vb size ts = H.block size := by
    have := vb_hdr size H
    rw [hcap] at this
    exact this
  have hm : (ts.1, size * ts.2) ∈ vb size ts ++ R' := by rw [vb, ite_eq_right (by omega)]; exact List.mem_append_left _ (List.mem_singleton_self _)
  have hmap := (own_live hb.call hm).1
  rw [hvb] at hb
  have hv : RawVec.RawVecAt st.data.dmem (bf c.m0 272) H := by
    refine ⟨by rw [hcap]; exact h1, ?_⟩
    rw [show bf c.m0 272 + 8#64 = bf c.m0 280 from bf_off c.m0 272 8]
    exact h2
  refine hb.reserve (h := H) (k := k) (n := 1) hj hp hpf hmal hre hE hS hpc (by decide) hdi (BitVec.eq_of_toNat_eq (by rw [hsi, hcap])) hdx hcx hr8 hv hsz (by rw [hcap]; exact hfit) hs hR fun σ2 h' st2 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 ↦ ?_
  rw [hcap] at u6 u9
  have hvb' : vb size (h'.ptr, h'.cap.toNat) = h'.block size := vb_hdr size h'
  rw [← hvb'] at u2
  have hm' : (h'.ptr, size * h'.cap.toNat) ∈ vb size (h'.ptr, h'.cap.toNat) ++ R' := by rw [vb, ite_eq_right (by simp only; omega)]; exact List.mem_append_left _ (List.mem_singleton_self _)
  have w2 := u5.2
  rw [show bf c.m0 272 + 8#64 = bf c.m0 280 from bf_off c.m0 272 8] at w2
  exact cont σ2 (h'.ptr, h'.cap.toNat) st2 u1 u2 u3 u4 u5.1 w2 (by simp only; omega) u7 (own_live u2.call hm').2.2.1 u8 (moved_bytesOf u9 hmap) u10

end

end

end ProverAsm.Bus.X64.Balance.CutState
