module

public import ProverAsm.Whir.Rec.Commit.MessageReturn
public import ProverAsm.Whir.Rec.Kit.Memcpy
public import ProverAsm.Whir.Rec.Commit.Root5
import all ProverAsm.Whir.Rec.Commit.Walks2
import ProverAsm.Heavy

/-!
# The encode without a gathered pass: the copy of the message (directives 2751 to 2780, x86-64)

- `message_copy`: the buffer of the copy, `memcpy`, and the codeword's record.
- `encode_message`: the whole way from 2719.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverX64V3Clmul.Runtime (MemoryAbort)
open ProverAsm.Model.Whir.Recursive (wordAt)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts at directives 2751 to 2766: the scalars, the message, the copy, its bytes, the plan. -/
def gB1 [Kraken.Labels] (m0 : MachineData) (L rate : Nat) (q w : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 20 => BitVec.ofNat 64 (2 ^ (L + 4))
  | 21 => BitVec.ofNat 64 rate
  | 26 => BitVec.ofNat 64 (3 * 2 ^ (L + 4))
  | 27 => q
  | 30 => gotAddr "memcpy"
  | 31 => w
  | 33 => BitVec.ofNat 64 (24 * 2 ^ (L + 4))
  | 37 => BitVec.ofNat 64 (L + rate)
  | 39 => BitVec.ofNat 64 rate
  | 45 => BitVec.ofNat 64 11
  | _ => 0

def limB3 : List (Nat × Nat × Nat) := [(0, 976, 1040)]

end

public section

theorem site_copy : (2757, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := site_mem 2757 (by decide +kernel)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L rate k c : Nat} {p : Array E} {q : BitVec 64} {st s0 : MachineState}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **From 2758 to `memcpy`**, or to the exit of a refused allocation, RAX the block `w`. -/
theorem copy_enter (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own st.data) (w96 : FrWord m0 96 q.toNat st.data) {w : BitVec 64} (rax : reg st.data .rax = w) (r12 : reg st.data .r12 = BitVec.ofNat 64 (24 * 2 ^ (L + 4)))
    (hpc : st.pc = Host.addrOf (k + 2758)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (refused : w = 0 → ∀ st', CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own st'.data → st'.pc = Host.addrOf (k + 7567) → reg st'.data .r14 = reg st.data .r14 → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (cont : w ≠ 0 → ∀ st', Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own (recFrame + 8) σ' lines' own [(0 - 8, 8 - 8)] st'.data → st'.pc = Kraken.label! "memcpy" → retOf st'.data = Host.addrOf (k + 2766) →
      reg st'.data .rdi = w → reg st'.data .rsi = q → reg st'.data .rdx = BitVec.ofNat 64 (24 * 2 ^ (L + 4)) → reg st'.data .rbp = w → reg st'.data .r12 = (Kraken.label! "memcpy").toBitVec →
      (∀ r ∈ [Reg64.rbx, .r13, .r15], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hro, hgw⟩ := got_readOk hE H hk (l := "memcpy") (by decide)
  have hA : Reads atB2 recFrame 8 S m0 st.data.dmem (gB1 m0 L 0 q w) [(gotAddr "memcpy", 8)] := ⟨rfl, fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hro, List.pairwise_singleton _ _, by decide⟩
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 w w) (BitVec.ofNat 64 0) = decide (w = 0) := reg_zero w
  refine ro_walk H hAr hA hk hS hp wB2 hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro x hx
    simp only [atB2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact rax
    · exact r12
  · intro x hx h0
    simp only [atB2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, by decide, w96⟩
    · exact absurd h0 (by decide)
  · intro x hx h0
    simp only [atB2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl h0
    · intro i hi
      have := known_word (d := st.data) hgw hi
      show st.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rfl
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · exact ⟨trivial, rfl, trivial⟩
  refine ⟨fun st1 hl hr1 ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 w w) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [hz] at h
    have hM := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (by decide)
    exact refused (of_decide_eq_true h) st1 hM.kept hl.2.2 (hl.1.regs .r14 _ rfl) hr1
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 w w) (BitVec.ofNat 64 0) = false := hl.2.1.1
    rw [hz] at h
    have hM := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
    refine cont (of_decide_eq_false h) st1 hM hl.2.2.1 hl.2.2.2 (hl.1.regs .rdi _ rfl) (hl.1.regs .rsi _ rfl) (hl.1.regs .rdx _ rfl) (hl.1.regs .rbp _ rfl) (hl.1.regs .r12 _ rfl) (fun r hr ↦ ?_) hr1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hl.1.regs .rbx _ rfl
    · exact hl.1.regs .r13 _ rfl
    · exact hl.1.regs .r15 _ rfl

/-- **From 2751 to 2780**: the message's copy is the codeword before its deep layers. -/
theorem message_copy (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hcopy : MemcpySpec rt Sr)
    (hSr : Sr + (recFrame + 8) ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own st.data) (hL : L ≤ 26) (hr1 : 1 ≤ rate) (hr2 : rate ≤ 24) (hsz : p.size = 2 ^ (L + 4)) (hq : (q, c) ∈ own)
    (hc : 24 * p.size ≤ c) (hes : EsAt st.data.dmem q p.toList) (w16 : FrWord m0 16 rate st.data) (w88 : FrWord m0 88 (2 ^ (L + 4)) st.data) (w96 : FrWord m0 96 q.toNat st.data) (w128 : FrWord m0 128 11 st.data)
    (w176 : FrWord m0 176 (3 * 2 ^ (L + 4)) st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (L + rate)) (r13 : reg st.data .r13 = 48) (r15 : reg st.data .r15 = BitVec.ofNat 64 rate) (hpc : st.pc = Host.addrOf (k + 2751))
    (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' w, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ'' lines' ((w, 8 * (3 * 2 ^ (L + 4))) :: own) [(0, 8), (968, 1032)] st'.data → st'.pc = Host.addrOf (k + 2780) →
      CodeAt m0 L rate p w (3 * 2 ^ (L + 4)) st'.data → reg st'.data .rax = 1 → reg st'.data .r12 = (Kraken.label! "memcpy").toBitVec → reg st'.data .r14 = fr m0 288 → reg st'.data .r15 = fr m0 3136 → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hrf : recFrame = 7816 := rfl
  have hpw : 2 ^ (L + 4) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp0 : 0 < 2 ^ (L + 4) := Nat.two_pow_pos _
  have e24 : 8 * (3 * 2 ^ (L + 4)) = 24 * 2 ^ (L + 4) := by omega
  -- to the allocation
  refine walk0 (g := gB1 m0 L rate q 0) H hAr hS hp hk wB1 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1' ↦ ?_, trivial⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact .inl rfl
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl, rfl, by decide, word_nat w88⟩
  obtain ⟨hM1, -, rg, -⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! rustAllocLabel ∧ retOf st1.data = Host.addrOf (k + (2757 + 1)) := hl.2.2
  have e33 : ∀ x : Nat, BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * x) :=
    fun x ↦ by
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      congr 1
      omega
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 (24 * 2 ^ (L + 4)) := (rg .rdi rfl).trans (e33 _)
  have h12 : reg st1.data .r12 = BitVec.ofNat 64 (24 * 2 ^ (L + 4)) := (rg .r12 rfl).trans (e33 _)
  have h14 : reg st1.data .r14 = 8 := rg .r14 rfl
  refine alloc_call halloc H hAr hSr hM1 hpc1.1 hpc1.2 site_copy (n := 24 * 2 ^ (L + 4)) (by rw [hdi, nat64 (by omega)]) (by omega) ((rg .rsi rfl).trans rfl) hr1' (fun st2 σ2 hk2 hf2 hpc2 hax hsv2 hstop hr2 ↦ ?_)
    fun st2 σ2 w hw0 hw8 hM2 hs2 hpc2 hax hsv2 hr2 ↦ ?_
  · have fr2 : reg st2.data .r14 = 8 := (hsv2 _ rfl).trans h14
    have w96' : FrWord m0 96 q.toNat st2.data := hf2.frWord (hM1.word w96 (by decide) (by decide)) (by decide) (by decide)
    exact copy_enter (s0 := st2) (L := L) hE H hAr hS hp hk2 w96' hax ((hsv2 _ rfl).trans h12) hpc2 (.refl _) (fun _ st3 hk3 hpc3 r14 hr3 ↦
      refused_exit H hAr hS hp hk3 hpc3 (r14.trans fr2) hr3 fun st4 hx hr4 ↦ stop st4 (hstop st4 hr4 hx)) fun h ↦ absurd rfl h
  have w96' : FrWord m0 96 q.toNat st2.data := hM2.word w96 (by decide) (by decide)
  refine copy_enter (L := L) hE H hAr hS hp hM2.kept w96' hax ((hsv2 _ rfl).trans h12) hpc2 hr2 (fun h ↦ absurd h hw0) fun _ st3 hM3 hpc3 hret3 rdi rsi rdx rbp r12 hrs hr3 ↦ ?_
  have hq3 : (q, c) ∈ (w, 24 * 2 ^ (L + 4)) :: own := List.mem_cons_of_mem _ hq
  refine memcpy_step hcopy H hAr hM3.kept (by decide) (by decide) hSr hpc3 hr3 rdi rsi (by rw [rdx, nat64 (by omega)]) hq (by rw [← hsz]; exact hc) fun st4 hpc4 hk4 hb4 hf4 ho4 hsv4 hr4 ↦ ?_
  have hf : FrSame m0 recFrame frN (frOf [(0, 0, 8)] ++ [(0 - 8, 8 - 8)] ++ []) st.data.dmem st4.data.dmem := (hM2.frame.trans hM3.frame).trans hf4
  have hown : OwnSame ((a.ps, 288) :: own) st.data.dmem st4.data.dmem := ((ownSame_cons (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact hM2.state) hM2.same).trans
    (ownSame_cons (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact hM3.state) (hM3.same.sub fun b hb ↦ List.mem_cons_of_mem _ hb))).trans ho4
  have sv : ∀ r ∈ [Reg64.rbx, .r13, .r15], reg st4.data r = reg st.data r := fun r hr ↦ by
    have h3 := hrs r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hsv4 _ rfl).trans (h3.trans ((hsv2 _ rfl).trans (rg .rbx rfl)))
    · exact (hsv4 _ rfl).trans (h3.trans ((hsv2 _ rfl).trans (rg .r13 rfl)))
    · exact (hsv4 _ rfl).trans (h3.trans ((hsv2 _ rfl).trans (rg .r15 rfl)))
  refine walk0 (g := gB1 m0 L rate q w) H hAr hS hp hk4 wB3 rfl rfl rfl rfl rfl rfl (hpc4.trans hret3) ?_ ?_ ⟨trivial, trivial⟩ hr4 ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
  · intro x hx
    simp only [atB3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((sv _ (by simp)).trans rbx))
    · exact .inr (.inr ((hsv4 _ rfl).trans rbp))
    · exact .inr (.inr ((hsv4 _ rfl).trans r12))
    · exact .inr (.inr ((sv _ (by simp)).trans r13))
    · exact .inr (.inr ((sv _ (by simp)).trans r15))
  · intro x hx
    simp only [atB3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨rfl, rfl, by decide, word_nat (hf.frWord w16 (by decide) (by decide))⟩
    · exact ⟨rfl, rfl, by decide, word_nat (hf.frWord w128 (by decide) (by decide))⟩
    · exact ⟨rfl, rfl, by decide, word_nat (hf.frWord w176 (by decide) (by decide))⟩
  obtain ⟨hM5, frw, rg5, rp5⟩ := leaf0 H hAr hS hk4 rfl rfl hl5 (f' := recFrame) (o := 8) rfl (by omega) (lim := limB3) (by decide +kernel) (by decide)
  have fw : ∀ {o v : Nat} {s : Sym}, hasWord atB3 wB3.S0 0 (o + 8) s = true → s.eval (atB3.envAt k (gB1 m0 L rate q w) st4.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → FrWord m0 o v st5.data := fun h e hv ↦ by
    have := frw h
    rwa [e, nat64 hv] at this
  have hMall : Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ2 lines' ((w, 8 * (3 * 2 ^ (L + 4))) :: own) [(0, 8), (968, 1032)] st5.data := by
    rw [e24]
    refine ⟨⟨hM5.kept, (hf.trans hM5.frame).mono (by decide), (hown.sub fun b hb ↦ List.mem_cons_of_mem _ hb).trans (hM5.same.sub fun b hb ↦ List.mem_cons_of_mem _ hb), fun b hb ↦ List.mem_cons_of_mem _ hb⟩, fun x hx ↦
      (hM5.state x hx).trans (hown _ List.mem_cons_self x hx)⟩
  have hlen : (polyWords p).length = 3 * 2 ^ (L + 4) := by rw [polyWords_len, hsz]
  have hks := message_ks hes
  have hbl := (hM5.kept.la.2.2 _ (hM5.kept.own.live _ List.mem_cons_self)).2.1
  have hwk : KsAt st5.data.dmem w (polyWords p) := by
    refine ⟨by rw [hlen, e24]; exact hbl, fun i hi ↦ ?_⟩
    have hl : ((polyWords p).flatMap K.toBytes).length = 24 * 2 ^ (L + 4) := by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen, e24]
    have hi' : i < 24 * 2 ^ (L + 4) := hl ▸ hi
    rw [hM5.same _ List.mem_cons_self _ (inRange_lt' hi'), ← hks.2 i hi]
    have hic : i < c := Nat.lt_of_lt_of_le hi' (by rw [← hsz]; exact hc)
    have hmq : Mapped st3.data.dmem q (24 * 2 ^ (L + 4)) := fun j hj ↦ (hM3.kept.la.2.2 _ (hM3.kept.own.live _ hq3)).1 j (Nat.lt_of_lt_of_le hj (by rw [← hsz]; exact hc))
    have h1 := ProverAsm.Bus.X64.LayoutTables.same_of_bytesOf hb4 hmq (o := 0) (m := 24 * 2 ^ (L + 4)) (by omega) i hi'
    have e0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by unfold off; simp
    rw [e0, e0] at h1
    rw [h1, hM3.same _ hq3 _ (inRange_lt' hic), hM2.same _ hq _ (inRange_lt' hic)]
  refine cont st5 σ2 w hMall hl5.2.2 ⟨rate, 11, L, polyWords p, fw (s := .var 37) (by decide +kernel) rfl (by omega), fw (s := .lit 48) (by decide +kernel) rfl (by decide), fw (s := .var 21) (by decide +kernel) rfl (by omega),
    fw (s := .var 39) (by decide +kernel) rfl (by omega), fw (s := .var 45) (by decide +kernel) rfl (by decide), fw (s := .var 26) (by decide +kernel) rfl (by omega), frw (v := .var 31) (by decide +kernel), fw (s := .var 26) (by decide +kernel) rfl (by omega),
    Nat.le_refl _, by omega, by omega, by rw [Nat.pow_add]; omega, hlen, hwk, hw0, hw8, fun r hr l hl ↦ ?_⟩ ((rg5 .rax rfl).trans rfl) ((rg5 .r12 rfl).trans rfl) (rp5 .r14 rfl) (rp5 .r15 rfl) hr5
  rw [before_none _ _ _ _ _ hr, Nat.add_sub_cancel]
  have hn : 3 * 2 ^ (L + 4) = 48 * 2 ^ L := by rw [Nat.pow_add]; omega
  have hm : (r * 48 + l) % (3 * 2 ^ (L + 4)) = r % 2 ^ L * 48 + l := by
    rw [hn, Nat.mod_mul, Nat.mul_comm r 48, Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mul_comm 48, Nat.add_comm]
  have hrm : r % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlt : r % 2 ^ L * 48 + l < 3 * p.size := by rw [hsz, hn]; omega
  rw [hm]
  simp [polyWords, hlt, hrm]

/-- **The encode without a gathered pass**, from 2719 to 2780. -/
theorem encode_message {StpS : MachineState → Prop} {Ss lanes : Nat} {d1 : DataMem} {ev tb' np up : BitVec 64} {ups : List (BitVec 64)} {ws : List (Nat × Nat)} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hcopy : MemcpySpec rt Sr) (hspec : WithMessageSpecTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off)
    (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hSr : Sr + (recFrame + 8) ≤ S) (hP : Planned rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 lanes L rate p q ws σ' lines' ev tb' np up ups st.data)
    (hws : ∀ w ∈ ws, clear frsG w.1 = true) (hq : (q, c) ∈ own1) (hc : 24 * p.size ≤ c) (hes : EsAt d1 q p.toList) (hplan : planDeepStart T (L + rate) 48 rate = rate) (rax : reg st.data .rax = BitVec.ofNat 64 (planParLog T (L + rate)))
    (r12 : reg st.data .r12 = BitVec.ofNat 64 L) (hpc : st.pc = Host.addrOf (k + 2719)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' lines'' f nf w n, Encoded rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 lanes L rate p ws σ'' lines'' ev tb' np up ups f nf w n st'.data → st'.pc = Host.addrOf (k + 2780) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hes0 : EsAt st.data.dmem q p.toList := ⟨hes.1, fun i hi ↦ by
    have hl := ProverAsm.Contract.Commit.length_flatMap_toBytes (polyWords p)
    rw [polyWords_bytes, polyWords_len] at hl
    rw [hP.mid.same _ hq _ (inRange_lt' (by show i < c; omega))]
    exact hes.2 i hi⟩
  refine message_return hE hI htb hp hspec hsink hSr hP hq hc hes0 hplan rax r12 hpc hr stop fun st1 σ1 l1 f nf hM1 hpc1 hntt hfull w128 w176 rbx r13 r15 hr1 ↦ ?_
  have hsub : ∀ b ∈ own1, b ∈ (f, nf) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) := hM1.sub
  have hes1 : EsAt st1.data.dmem q p.toList := ⟨hes.1, fun i hi ↦ by
    have hl := ProverAsm.Contract.Commit.length_flatMap_toBytes (polyWords p)
    rw [polyWords_bytes, polyWords_len] at hl
    rw [hM1.same _ hq _ (inRange_lt' (by show i < c; omega))]
    exact hes0.2 i hi⟩
  refine message_copy hE hI htb hp halloc hcopy hSr hM1.kept hP.rows.2 hP.rateOk.1 hP.rateOk.2 hP.size (hsub _ hq) hc hes1 (hM1.word hP.w16 (by decide) (by decide)) (hM1.word hP.w88 (by decide) (by decide)) (hM1.word hP.w96 (by decide) (by decide))
    w128 w176 rbx r13 r15 hpc1 hr1 stop fun st2 σ2 w hM2 hpc2 hcode rax2 r12' r14' r15' hr2 ↦ ?_
  have hT : ∀ b ∈ tabBlocks ev tb' (L + rate), b ∈ (f, nf) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) := fun b hb ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hb))
  have hall := hP.mid.trans_keep (hM1.trans_keep (hM2.less hsub))
  have hnd := own_nodup hM2.kept.own hM2.kept.la
  obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
  obtain ⟨n3, n4⟩ := List.nodup_cons.mp n2
  have hmem : ∀ {b : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)}, b ∈ (f, nf) :: (w, 8 * (3 * 2 ^ (L + 4))) :: l ↔ b ∈ (w, 8 * (3 * 2 ^ (L + 4))) :: (f, nf) :: l := fun {b l} ↦ by simp only [List.mem_cons]; tauto
  refine cont st2 σ2 l1 f nf w (3 * 2 ^ (L + 4)) ⟨⟨⟨hall.kept.reorder H (fun b hb ↦ hmem.mp hb) ?_, ?_, hall.same, fun b hb ↦ hmem.mpr (hall.sub b hb)⟩, hall.state⟩,
    ntt_kept hM2 (by decide) hntt hT, hfull.keep hM2.frame (by decide) (hM2.same.sub fun b hb ↦ ?_), hcode, hP.words.keep ?_ hws, rax2, r12', r14', r15'⟩ hpc2 hr2
  · refine List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_cons.mpr ⟨fun h ↦ n1 (List.mem_cons_of_mem _ h), n4⟩⟩
    rcases List.mem_cons.mp h with h | h
    · exact n1 (h ▸ List.mem_cons_self)
    · exact n3 h
  · exact hP.mid.frame.trans ((hM1.frame.trans hM2.frame).mono (by decide))
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
  · exact (hM1.frame.trans hM2.frame).mono (by decide)

end

end

#guard_axioms message_copy
#guard_axioms encode_message

end ProverAsm.Whir.Rec.Commit
