module

public import ProverAsm.Whir.Rec.Commit.RowsWalk
public import ProverAsm.Whir.Rec.Commit.Root5
public import ProverAsm.Whir.Rec.Commit.MessageReturn
import ProverAsm.Commit.X64.Keep.Post
import all ProverAsm.Whir.Rec.Commit.Walks2
import ProverAsm.Heavy

/-!
# The encode with a gathered pass: `transform` and the codeword's record (directives 2698 to 2780, x86-64)

- `rows_return`: the call, from the premise `RecSink`. `rows_record`: the codeword's record in the frame.
- `encode_rows`: the whole way from 2604.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverX64V3Clmul.Runtime (MemoryAbort)
open ProverAsm.Model.Whir.Recursive (wordAt)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts at directive 2699: the codeword's buffer and words, and the plan that `transform` gives back. -/
def gA4 [Kraken.Labels] (m0 : MachineData) (L rate deep maxG : Nat) (w : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 30 => gotAddr "memcpy"
  | 31 => w
  | 32 => BitVec.ofNat 64 (2 ^ (L + rate) * 48)
  | 40 => BitVec.ofNat 64 (L + rate)
  | 41 => BitVec.ofNat 64 48
  | 42 => BitVec.ofNat 64 rate
  | 43 => BitVec.ofNat 64 deep
  | 44 => BitVec.ofNat 64 maxG
  | _ => 0

/-- The ranges that the walk writes. -/
def limA4 : List (Nat × Nat × Nat) := [(0, 296, 336), (0, 976, 1040)]

/-- **What `transform` leaves of the codeword**: the plan at 3136, its flag, and the words before the deep layers in `w`. -/
def RowsLeft (m0 : MachineData) (L rate deep maxG : Nat) (p : Array E) (w : BitVec 64) (m : MachineData) : Prop :=
  FrWord m0 3136 (L + rate) m ∧ FrWord m0 3144 48 m ∧ FrWord m0 3152 rate m ∧ FrWord m0 3160 deep m ∧ FrWord m0 3168 maxG m ∧ m.dmem.get? (fr m0 3176) = some 1 ∧ maxG < 2 ^ 64 ∧ rate ≤ deep ∧ deep ≤ L + rate ∧
    KsAt m.dmem w (List.ofFn (n := 2 ^ (L + rate) * 48) fun i ↦ beforeDeepAt (L + rate) rate deep (fun c ↦ (List.range (2 ^ L)).toArray.map fun x ↦ wordAt p (x * 48 + c)) (i.val / 48) (i.val % 48))

end

public section

theorem flag_one {d : DataMem} {a : BitVec 64} {b : Bool} (h : BytesAt d a [1]) (h' : BytesAt d a [if b = true then 1 else 0]) : b = true := by
  have h1 := h 0 (by decide)
  have h2 := h' 0 (by simp)
  rw [h1] at h2
  cases b
  · simp at h2
  · rfl

section
variable [Host] {StpS : MachineState → Prop} {rt : Runtime} {S Sr Ss : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {lanes L rate k c : Nat} {p : Array E} {w q ev tb' np up : BitVec 64} {ups : List (BitVec 64)} {ws : List (Nat × Nat)} {st s0 : MachineState}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The call of `transform`.** The memory is compared with that of its entry. -/
theorem rows_return (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hspec : TransformRowsSpecOnceTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off) (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own st.data) (hL1 : 1 ≤ L) (hL2 : L ≤ 26) (hr1 : 1 ≤ rate) (hr2 : rate ≤ 24) (hN : L + rate ≤ 48) (hsz : p.size = 2 ^ (L + 4))
    (hplan : rate < planDeepStart T (L + rate) 48 rate ∧ planDeepStart T (L + rate) 48 rate < L + rate) (hB : RowBlocks L rate c p w q ev tb' own) (hw8 : w.toNat % 8 = 0) (hntt : NttAt st.data.dmem (fr m0 1504) ev tb' (L + rate))
    (hes : EsAt st.data.dmem q p.toList) (hC : RowCall m0 L rate w q p st.data) (hbld : BuilderAt st.data.dmem (fr m0 1168) lanes (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) np up ups none)
    (hap : (builderRegions (fr m0 1168) np up ups none (Builder.new (2 ^ (L + rate)) 48 48 48 lanes)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hal : ∀ u ∈ ups, u.toNat % 8 = 0) (w136 : FrWord m0 136 (fr m0 1168).toNat st.data)
    (hsub : ∀ b ∈ own1, b ∈ own) (hown : ∀ b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes), b ∈ own ∧ b ∉ own1)
    (hnb : ∀ b ∈ [(w, 8 * (2 ^ (L + rate) * 48)), (q, c), (ev, 8 * (nttEvals (L + rate)).length), (tb', tableBytes * (L + rate))], b ∉ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes))
    (hw1 : (w, 8 * (2 ^ (L + rate) * 48)) ∉ own1) (hpc : st.pc = Kraken.label! transformLabel)
    (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' lines'' f n deep maxG, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own1 recFrame σ'' lines'' ((f, n) :: own) [(1168, 1496), (3136, 3184), (288, 320)] st'.data → st'.pc = retOf st.data →
      NttAt st'.data.dmem (fr m0 1504) ev tb' (L + rate) → SinkDone m0 lanes L rate p np up ups f n st'.data → RowsLeft m0 L rate deep maxG p w st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hplain := rows_plain hE hI htb hk hSr hN hr1 hsz hplan hB hw8 hntt hes hC
  have hreg : (rowArgs m0 L rate w q p).regions (reg st.data .rdi) (reg st.data .rsi) ev tb' = rowRegs m0 L rate w q ev tb' p := by rw [hC.rdi, hC.rsi]; exact row_regions hsz
  have hrs : ∀ r ∈ rowsInputs (rowArgs m0 L rate w q p) (reg st.data .rdi) (reg st.data .rsi) ev tb', (∃ o, r.1 = fr m0 o ∧ o + r.2 + 48 ≤ recFrame ∧ (o + r.2 ≤ 136 ∨ 144 ≤ o) ∧ (o + r.2 ≤ 1168 ∨ 1496 ≤ o)) ∨
      (∃ b ∈ own, b ∉ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ∧ r.1 = b.1 ∧ r.2 ≤ b.2) ∨ r ∈ tableRegions transformTables ++ tableRegions runLayersTables ++ [(addrOf inTaskTlsIndexLabel, 16),
        (addrOf scratchTlsIndexLabel, 16), (addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall, 8), (addrOf sinkL + BitVec.ofNat 64 vtableCall, 8)] := fun r hr ↦ by
    unfold rowsInputs at hr
    rw [hreg] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inl ⟨3136, rfl, show 3136 + 48 + 48 ≤ recFrame by decide, .inr (by decide), .inr (by decide)⟩
        · exact .inl ⟨400, rfl, show 400 + 40 + 48 ≤ recFrame by decide, .inr (by decide), .inl (show 400 + 40 ≤ 1168 by decide)⟩
        · exact .inr (.inl ⟨_, hB.heldW, hnb _ (by simp), rfl, Nat.le_refl _⟩)
        · exact .inl ⟨288, rfl, show 288 + 32 + 48 ≤ recFrame by decide, .inr (by decide), .inl (show 288 + 32 ≤ 1168 by decide)⟩
        · exact .inr (.inl ⟨_, hB.heldQ, hnb _ (by simp), rfl, by have := hB.size; show 8 * (3 * p.size) ≤ c; omega⟩)
        · exact .inl ⟨1504, rfl, show 1504 + 48 + 48 ≤ recFrame by decide, .inr (by decide), .inr (by decide)⟩
        · exact .inr (.inl ⟨_, hB.heldEv, hnb _ (by simp), rfl, Nat.le_refl _⟩)
        · exact .inr (.inl ⟨_, hB.heldTb, hnb _ (by simp), rfl, Nat.le_refl _⟩)
      · exact .inr (.inr (List.mem_append_left _ (List.mem_append_left _ hr)))
    · refine .inr (.inr (List.mem_append_right _ ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr rfl))
  obtain ⟨j, J, Hp, s1, s2, s3, s4, s6, s5⟩ := hsink st.data σ' lines' own L rate p (rowArgs m0 L rate w q p) np up ups (rowsInputs (rowArgs m0 L rate w q p) (reg st.data .rdi) (reg st.data .rsi) ev tb') hk hL1 hL2 hr1 hr2
    hsz hbld hap hal (fun b hb ↦ (hown b hb).1) w136 rfl rfl rfl rfl rfl rfl rfl rfl hrs
  have hwr : (w, 8 * (2 ^ (L + rate) * 48)) ∈ rowsInputs (rowArgs m0 L rate w q p) (reg st.data .rdi) (reg st.data .rsi) ev tb' := by
    unfold rowsInputs
    rw [hreg]
    exact List.mem_append_left _ (List.mem_append_left _ (by simp [rowRegs]))
  have hntt' : NttAt st.data.dmem (reg st.data .rsi) ev tb' (rowArgs m0 L rate w q p).N := by rw [hC.rsi]; exact hntt
  have hpre := rowsPre_of hplain s1 (s6 ev tb' hntt' fun _ h ↦ h)
  refine call_step_or (l := transformLabel) (spec_or (hspec σ' T pool wp { sc with lines := lines' } (rowArgs m0 L rate w q p) (polyWords p) j J Hp htb rfl s2 s3 s4 fun q' hq' ↦ (s1.inputs q' ⟨_, hwr, hq'⟩).2)) hpc hpre hr (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st2 h1 h2 ↦ stop st2 (rec_memory transform_callee 2698 site_transform (by decide +kernel) hr hpc h1 h2)
  obtain ⟨hpost, hflag, -⟩ := hq2
  obtain ⟨σ'', lines'', hran⟩ := SinkRan.of_rows hpost
  have hWr : ∀ q', InRange (reg st.data .rdi) 48 q' ∨ InRange w (8 * (2 ^ (L + rate) * 48)) q' ∨ InRange (fr m0 288) 32 q' → InRange (fr m0 3136) 48 q' ∨ InRange w (8 * (2 ^ (L + rate) * 48)) q' ∨ InRange (fr m0 288) 32 q' := fun q' h ↦ by rwa [hC.rdi] at h
  have hdone := s5 st2.data σ'' lines'' _ (fun q' h ↦ by
    have h := hWr q' h
    have hin : ∀ r ∈ rowRegs m0 L rate w q ev tb' p, InRange r.1 r.2 q' → InRegions (rowsInputs (rowArgs m0 L rate w q p) (reg st.data .rdi) (reg st.data .rsi) ev tb') q' := fun r hr hx ↦
      ⟨r, by unfold rowsInputs; rw [hreg]; exact List.mem_append_left _ (List.mem_append_left _ hr), hx⟩
    rcases h with h | h | h
    · exact hin (fr m0 3136, 48) (by simp [rowRegs]) h
    · exact hin (w, _) (by simp [rowRegs]) h
    · exact hin (fr m0 288, 32) (by simp [rowRegs]) h) hran
  obtain ⟨f, n, hM2, hfull, hoth, hsv⟩ := sink_back (L1 := [(1168, 1496), (3136, 3184), (288, 320)]) H hAr hSr ((Mid.start hk).less hsub) (lanes := lanes) (L := L) (rate := rate) (p := p) hown hran (fun q' h ↦ by
    rcases hWr q' h with h | h | h
    · exact .inl ⟨3136, 48, h, by decide, by simp⟩
    · exact .inr ⟨_, hB.heldW, hw1, h⟩
    · exact .inl ⟨288, 32, h, by decide, by simp⟩) List.mem_cons_self hsp2 hdone
  rw [List.nil_append] at hM2
  have hS : recFrame + 8 ≤ S := by omega
  have hnd := hB.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hot : ∀ b ∈ own, b ≠ (w, 8 * (2 ^ (L + rate) * 48)) → b ∉ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) → ∀ i < b.2, st2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb hne hnb i hi ↦ hoth b hb (fun q' hx h ↦ by
      rcases hWr q' h with h | h | h
      · exact hk.own_stk H hb hx (frame_stk H hS (by decide) h)
      · exact hne (live_eq hk.la (hk.own.live _ hb) (hk.own.live _ hB.heldW) hx h)
      · exact hk.own_stk H hb hx (frame_stk H hS (by decide) h)) hnb _ (inRange_lt' hi)
  have hn2 : NttAt st2.data.dmem (fr m0 1504) ev tb' (L + rate) := Eqs.ntt (hM2.frame.fr (o := 1504) (n := 48) (by decide) (by decide)) (hot _ hB.heldEv (fun h ↦ hnd.1.2.1 h.symm) (hnb _ (by simp)))
    (hot _ hB.heldTb (fun h ↦ hnd.1.2.2 h.symm) (hnb _ (by simp))) hntt
  obtain ⟨-, -, b, deep, maxG, -, -, -, -, -, -, p0, p8, p16, p24, p32, pd1, pd2, p40, -, -, pw⟩ := hpost
  rw [hC.rdi] at p0 p8 p16 p24 p32 p40 hflag
  have hb := flag_one hflag p40
  subst hb
  rw [off_frame] at p8 p16 p24 p32 hflag
  have un : ∀ {o v : Nat}, UsizeAt st2.data.dmem (fr m0 o) v → FrWord m0 o v st2.data := fun h ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
  have hww := (hM2.kept.la.2.2 _ (hM2.kept.own.live _ (List.mem_cons_of_mem _ hB.heldW))).2.1
  refine cont st2 σ'' lines'' f n deep maxG hM2 hpc2 hn2 hfull ⟨un p0, un p8, un p16, un p24, un p32, ?_, p32.1, pd1, pd2, ?_⟩ hsv hr2
  · have := hflag 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · refine ProverAsm.Commit.X64.Keep.ksAt_ofFn hww fun r hr l hl ↦ ?_
    have h := pw r hr l hl
    rw [ite_eq_left rfl] at h
    have e : beforeDeepAt (L + rate) rate deep (rowArgs m0 L rate w q p).lane (0 + r) l = beforeDeepAt (L + rate) rate deep (fun c ↦ (List.range (2 ^ L)).toArray.map fun x ↦ wordAt p (x * 48 + c)) r l := by
      rw [Nat.zero_add]
      unfold beforeDeepAt
      congr 3
      show laneMsg (rowsAsLanes (polyWords p) 48 (2 ^ L)) 48 48 (2 ^ (L + rate - rate)) l = _
      rw [Nat.add_sub_cancel]
      exact enc_lane hsz hl
    rw [← e]
    exact h

/-- **From 2699 to 2780**: the codeword's record. -/
theorem rows_record (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own st.data) (hN : L + rate ≤ 48) {deep maxG : Nat} (hl : RowsLeft m0 L rate deep maxG p w st.data) (hwo : (w, 8 * (2 ^ (L + rate) * 48)) ∈ own) (hw8 : w.toNat % 8 = 0)
    (rbx : reg st.data .rbx = w) (rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ (L + rate) * 48)) (r14 : reg st.data .r14 = fr m0 288) (r15 : reg st.data .r15 = fr m0 3136) (hpc : st.pc = Host.addrOf (k + 2699)) (hr : Reaches s0 st)
    {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ' lines' own (frOf limA4) st'.data → st'.pc = Host.addrOf (k + 2780) → CodeAt m0 L rate p w (2 ^ (L + rate) * 48) st'.data → reg st'.data .rax = 1 →
      reg st'.data .r12 = (Kraken.label! "memcpy").toBitVec → reg st'.data .r14 = fr m0 288 → reg st'.data .r15 = fr m0 3136 → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hpw : 2 ^ (L + rate) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hN
  obtain ⟨w0, w1, w2, w3, w4, wf, hmg, hd1, hd2, hks⟩ := hl
  obtain ⟨hro, hgw⟩ := got_readOk hE H hk (l := "memcpy") (by decide)
  have hA : Reads atA4 recFrame 8 S m0 st.data.dmem (gA4 m0 L rate deep maxG w) [(gotAddr "memcpy", 8)] := ⟨rfl, fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hro, List.pairwise_singleton _ _, by decide⟩
  have fw0 : ∀ {o : Nat} {v : BitVec 64}, FrWord m0 o v.toNat st.data → ∀ i < 8, st.data.dmem.get? ((atA4.envAt k (gA4 m0 L rate deep maxG w) st.data).base 0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf v i) := fun {o v} h i hi ↦ by
    have hx := known_word h hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hA.ptr (k := k) o]
    exact hx
  refine walk_step hp wA4 hpc (hA.wf H hAr hk hS) (Cut2.match_of (fun x hx ↦ ?_) (fun x hx i hi ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ absurd hx List.not_mem_nil) (fun x hx ↦ absurd hx List.not_mem_nil) fun x hx ↦ absurd hx List.not_mem_nil)
    ⟨trivial, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atA4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hk.rsp.trans ((by unfold slot; simp : _ = slot m0 recFrame 0).trans (hA.eval_ptr (k := k) 0).symm)
    · exact rbx
    · exact rbp
    · exact r14.trans (hA.eval_ptr (k := k) 288).symm
    · exact r15.trans (hA.eval_ptr (k := k) 3136).symm
  · simp only [atA4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fw0 (o := 3136) (word_nat w0) i hi
    · exact fw0 (o := 3144) (word_nat w1) i hi
    · exact fw0 (o := 3152) (word_nat w2) i hi
    · exact fw0 (o := 3160) (word_nat w3) i hi
    · exact fw0 (o := 3168) (word_nat w4) i hi
    · obtain rfl : i = 0 := by have hi : i < 1 := hi; omega
      have e := hA.ptr (k := k) 3176
      show st.data.dmem.get? ((atA4.envAt k (gA4 m0 L rate deep maxG w) st.data).base 0 + BitVec.ofNat 64 (3176 + 8)) = _
      rw [e]
      exact wf.trans (congrArg some (by decide : (1 : UInt8) = Sym.byteOf (BitVec.ofNat 64 1) 0))
    · have := known_word (d := st.data) hgw hi
      show st.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
  · obtain rfl := List.mem_singleton.mp hx
    rfl
  have hM := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame) (o := 8) rfl (by omega) (lim := limA4) (by decide +kernel) (by decide)
  have fw : ∀ {o v : Nat} {s : Sym}, hasWord atA4 wA4.S0 0 (o + 8) s = true → s.eval (atA4.envAt k (gA4 m0 L rate deep maxG w) st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → FrWord m0 o v st1.data := fun h e hv ↦ by
    have := ro_fr hA hl h
    rwa [e, nat64 hv] at this
  have hks1 : KsAt st1.data.dmem w _ := ⟨hks.1, fun i hi ↦ by
    have hl' := hi
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_ofFn] at hl'
    rw [hM.same _ hwo _ (inRange_lt' hl')]
    exact hks.2 i hi⟩
  have hbl := (hk.la.2.2 _ (hk.own.live _ hwo)).2.2.1
  refine cont st1 hM hl.2.2 ⟨deep, maxG, L + rate, _, fw (s := .var 40) (by decide +kernel) rfl (by omega), fw (s := .var 41) (by decide +kernel) rfl (by decide), fw (s := .var 42) (by decide +kernel) rfl (by omega),
    fw (s := .var 43) (by decide +kernel) rfl (by omega), fw (s := .var 44) (by decide +kernel) rfl hmg, fw (s := .var 32) (by decide +kernel) rfl (by omega), ro_fr hA hl (v := .var 31) (by decide +kernel), fw (s := .var 32) (by decide +kernel) rfl (by omega),
    hd1, hd2, Nat.sub_le _ _, Nat.mul_comm _ _, List.length_ofFn, hks1, hbl, hw8, fun r hr l hl ↦ ?_⟩ ((hl.1.regs .rax _ rfl).trans rfl) ((hl.1.regs .r12 _ rfl).trans rfl) ((hl.1.regs .r14 _ rfl).trans (hA.eval_ptr (k := k) 288))
    ((hl.1.regs .r15 _ rfl).trans (hA.eval_ptr (k := k) 3136)) hr1
  have hlt : r * 48 + l < 2 ^ (L + rate) * 48 := by omega
  have e1 : (r * 48 + l) / 48 = r := by omega
  have e2 : (r * 48 + l) % 48 = l := by omega
  rw [Nat.mod_eq_of_lt hlt]
  simp [hlt, e1, e2]

/-- **The encode with a gathered pass**, from 2604 to 2780. -/
theorem encode_rows (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr)
    (hspec : TransformRowsSpecOnceTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off) (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hSr : Sr + (recFrame + 8) ≤ S)
    (hP : Planned rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 lanes L rate p q ws σ' lines' ev tb' np up ups st.data) (hws : ∀ w ∈ ws, clear frsG w.1 = true) (hq : (q, c) ∈ own1) (hc : 24 * p.size ≤ c) (hes : EsAt d1 q p.toList)
    (hplan : rate < planDeepStart T (L + rate) 48 rate) (r14 : reg st.data .r14 = BitVec.ofNat 64 rate) (hpc : st.pc = Host.addrOf (k + 2604)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' lines'' f nf w n, Encoded rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 lanes L rate p ws σ'' lines'' ev tb' np up ups f nf w n st'.data → st'.pc = Host.addrOf (k + 2780) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨n1, n2, n3⟩ := hP.blocks
  obtain ⟨hL1, hL2⟩ := hP.rows
  obtain ⟨hr1, hr2⟩ := hP.rateOk
  have hsub : ∀ b ∈ own1, b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  have hT : ∀ b ∈ tabBlocks ev tb' (L + rate), b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1) := fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  refine rows_buffer H hAr hp halloc hSr hP.mid.kept hP.small hr2 hP.r8 hP.r13 r14 hpc hr stop fun st1 σ1 w hw0 hw8 hM1 hpc1 b1 b2 b3 b4 q1 ↦ ?_
  have hwn := (List.nodup_cons.mp (own_nodup hM1.kept.own hM1.kept.la)).1
  refine rows_div H hAr hS hp hM1.kept hP.small b1 b2 b3 b4 hpc1 q1 fun st2 hM2 hpc2 c0 c1 c2 c3 c4 c5 q2 ↦ ?_
  have hM12 := hM1.trans_keep (hM2.less hM1.sub)
  refine rows_enter H hAr hS hp hM2.kept hP.small hr1 hP.size c0 c1 c2 c3 c4 c5 (hM12.word hP.w16 (by decide) (by decide)) (hM12.word hP.w96 (by decide) (by decide)) hpc2 q2 fun st3 hM3 hpc3 hret hC e1 e2 e3 e4 q3 ↦ ?_
  have hM13 := hM12.trans_keep (hM3.less hM1.sub)
  have hes3 : EsAt st3.data.dmem q p.toList := ⟨hes.1, fun i hi ↦ by
    have hl := ProverAsm.Contract.Commit.length_flatMap_toBytes (polyWords p)
    rw [polyWords_bytes, polyWords_len] at hl
    have hi' : InRange q c (q + BitVec.ofNat 64 i) := inRange_lt' (by omega)
    rw [hM13.same _ (hsub _ hq) _ hi', hP.mid.same _ hq _ hi']
    exact hes.2 i hi⟩
  have hqo : (q, c) ∉ tabBlocks ev tb' (L + rate) := fun h ↦ n3 _ h hq
  have hB : RowBlocks L rate c p w q ev tb' ((w, 8 * (2 ^ (L + rate) * 48)) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1))) := by
    refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ (hsub _ hq), List.mem_cons_of_mem _ (hT _ List.mem_cons_self), List.mem_cons_of_mem _ (hT _ (List.mem_cons_of_mem _ List.mem_cons_self)), hc,
      List.nodup_cons.mpr ⟨fun h ↦ hwn ?_, List.nodup_cons.mpr ⟨hqo, n2⟩⟩⟩
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact hsub _ hq
    · exact hT _ h
  refine rows_return hE hI htb hspec hsink hSr hM3.kept hL1 hL2 hr1 hr2 hP.small hP.size ⟨hplan, hP.deep⟩ hB hw8 (ntt_kept hM13 (by decide) hP.ntt hT) hes3 hC (builder_kept hM13 (by decide) hP.builder fun b hb ↦ List.mem_append_left _ hb)
    hP.apart hP.counters (hM13.word hP.w136 (by decide) (by decide)) (own1 := own1) (fun b hb ↦ List.mem_cons_of_mem _ (hsub b hb)) (fun b hb ↦ ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hb), (n1 b hb).2⟩) (fun b hb h ↦ ?_)
    (fun h ↦ hwn (hsub _ h)) hpc3 q3 stop fun st4 σ4 l4 f nf deep maxG hM4 hpc4 hntt4 hfull hleft hsv q4 ↦ ?_
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hwn (List.mem_append_left _ h)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact (n1 _ h).2 hq
      · exact (n1 _ h).1 hb
  refine rows_record hE H hAr hS hp hM4.kept hP.small hleft (List.mem_cons_of_mem _ List.mem_cons_self) hw8 ((hsv _ rfl).trans e1) ((hsv _ rfl).trans e2) ((hsv _ rfl).trans e3) ((hsv _ rfl).trans e4) (hpc4.trans hret) q4
    fun st5 hM5 hpc5 hcode f1 f2 f3 f4 q5 ↦ ?_
  have hall := hP.mid.trans_keep ((hM13.less hsub).trans_keep (hM4.trans_keep (hM5.less hM4.sub)))
  have hf5 := (hM13.frame.trans (hM4.frame.trans hM5.frame))
  exact cont st5 σ4 l4 f nf w (2 ^ (L + rate) * 48) ⟨⟨⟨hall.kept, hP.mid.frame.trans (hf5.mono (by decide)), hall.same, hall.sub⟩, hall.state⟩,
    ntt_kept hM5 (by decide) hntt4 fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hT b hb)), hfull.keep hM5.frame (by decide) (hM5.same.sub fun b hb ↦ (by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)))), hcode, hP.words.keep (hf5.mono (by decide)) hws, f1, f2, f3, f4⟩ hpc5 q5

end

end

#guard_axioms rows_return
#guard_axioms rows_record
#guard_axioms encode_rows

end ProverAsm.Whir.Rec.Commit
