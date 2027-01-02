module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MapsHeld
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
import ProverAsm.Heavy

/-!
# The calls and the loop of a padding row, in the run of `prove_layer` (x86-64)

- `memsetG`: a call of `memset`, with any number of bytes; `memset0`: with none;
- `layerG`: a call of `Witness::layer` for a block that the witness has;
- `padRowG`: the loop that writes the row (`4682` to `4948`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ProverX64V3Clmul.DispKit (scratchRet_stk)
open ProverX64V3Clmul.KeccakGkr.WitLayer (WitV WitAt WitFp blocksOf HasBlock witFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass (BlkJob mapRowM)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)

public section

variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 st : MachineState} {M : MachineState → Prop} {j S' : Nat}

/-- **A call that writes its own stack only.** -/
theorem quietG (he : LEntry c) {l : Label} (H : AtCall k c lines bl sp pf pv σ l j st) (hS : Fits c S') {P : MachineData → Prop}
    (h : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ SameOutside st.data.dmem st'.data.dmem (scratch st.data S') ∧ ((∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Kept st.data.dmem st'.data.dmem) ∧
      st'.data.df = false ∧ P st'.data) st)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ j st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16)] st.data.dmem st'.data.dmem) → P st'.data → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨-, -, hSi'⟩ := H.run.callPre he H.rsp H.df hS
  refine (Goes.of h).bind fun st' ⟨h1, h2, h6, h3, h4, h7⟩ ↦ ?_
  have hk : ∀ q, scratch st.data S' q → scratchRet c.m0 c.N q := fun q hq ↦ he.stk_ret (scratchRet_stk he.frameOk.1 H.rsp hSi' (scratch_ret hq))
  have hF : Skip.Frame c.rt σ σ (scratch st.data S') (fun _ ↦ False) st.data st'.data :=
    Skip.Frame.of_heap_writes H.run.frame.2.1 H.run.frame.2.2.1 H.run.frame.2.2.2.2.2.1 h3.2 h6 (fun q hq ho ↦ H.run.fix_off he (.inl (hk q hq)) (.inl ho)) (fun q hq ↦ H.run.stackMapped he (hk q hq))
      fun l hl i hi hq ↦ (H.run.got_off he hl hi).1 (hk _ hq)
  obtain ⟨a1, a2⟩ := H.run.after (D := fun _ ↦ False) (bl' := bl) he H.rsp H.df hS hF h2 h4 (h3.1 .rbp rfl) (List.mem_singleton_self _) (fun q hq ↦ .inl hq) (fun _ hq ↦ hq.elim) (fun _ hq ↦ hq.elim)
    (fun _ hb ↦ .inl hb) (fun _ hb ↦ .inl hb) (fun b hb ↦ ⟨(H.run.blocks b hb).1, .inl hb⟩) H.run.blApart
  exact cont st' (H.back he h1 h3.1 a2 (fun q hq ↦ (hq.elim id id).elim) a1) h3.1 (fun K hK ↦ a2.eff fun b hb q hq ↦ ⟨(hK b hb).keep he H.run hq, id, id⟩) h7

/-- **A call of `memset` with no byte to write.** -/
theorem memset0 (L : Lib c S') (he : LEntry c) (H : AtCall k c lines bl sp pf pv σ "memset" j st) (hn : reg st.data .rdx = 0) (hap : Apart (reg st.data .rdi) 0 (rspOf st.data) 8)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ j st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16)] st.data.dmem st'.data.dmem) → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨hpre, hcr, -⟩ := H.run.callPre he H.rsp H.df L.fits
  have hn' : (reg st.data .rdx).toNat = 0 := by rw [hn]; rfl
  have hno : ∀ q, ¬InRange (reg st.data .rdi) (reg st.data .rdx).toNat q := fun q hq ↦ by rw [hn'] at hq; exact Nat.not_lt_zero _ hq
  refine quietG (P := fun _ ↦ True) he H L.fits ((Spec.apply L.memset H.pc ⟨⟨Skip.StackOk.zero hpre.1, by rw [hn']; exact fun _ h ↦ absurd h (Nat.not_lt_zero _), by unfold NoWrap; rw [hn']; exact Nat.le_of_lt (BitVec.isLt _), by rw [hn']; exact hap⟩, hpre.1,
    .of_rt hcr hpre fun q hq ↦ absurd hq (hno q)⟩).mono fun st' ⟨h1, h2, hup, hdf'⟩ ↦ ?_) fun st' a1 a2 a3 _ ↦ cont st' a1 a2 a3
  obtain ⟨⟨d, ⟨-, -, hs, hsv⟩, hsd⟩, hk⟩ := hup
  exact ⟨h1, h2, fun p hp ↦ (hsd p hp).trans (hs p (hno p)), ⟨fun r hr ↦ hsv.1 r hr, hk⟩, hdf', trivial⟩

/-- **A call of `memset`** that writes `n` zeros to the frame's byte `od`. -/
theorem memsetG (L : Lib c S') (he : LEntry c) (H : AtCall k c lines bl sp pf pv σ "memset" j st) {od n : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 od) (hn : reg st.data .rdx = BitVec.ofNat 64 n) (h0 : 0 < n) (h1 : 16 ≤ od ∧ od + n ≤ 74480)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ j st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16), (od, od + n)] st.data.dmem st'.data.dmem) → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨-, -, l3, l4⟩ := he.l_ok
  have hl := (rspOf c.m0).isLt
  refine fun hr ↦ H.memset L he hr hdi (by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) h0 (ToSkip.fr_nw he h1.2) (dr := [(0, 16), (od, od + n)]) (ToSkip.fr_dst h1.1 h1.2 (by simp)) (List.mem_cons_self ..)
    fun st' H' K' _ hr' ↦ cont st' H' K'.regs (fun K hK ↦ K'.lst.eff fun b hb q hq ↦ ⟨(hK b hb).keep he H.run hq, id, fun hq' ↦ ?_⟩) hr'
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq'
  rw [Prove.add_add_ofNat] at hq
  exact ((hK b hb).keep he H.run hq).2.2 (he.frameOk.1.frame_stack (show od + i < 74480 by omega))

/-- **A call of `Witness::layer`** for a block that the witness has: RAX has its address, and it is among the witness's bytes. -/
theorem layerG (he : LEntry c) {kw : Nat} (hpw : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.WitnessLayer.code kw) (H : AtCall k c lines bl sp pf pv σ Skip.layerLabel j st) {V : WitV} (hV : WitAt c.wit V c.m0.dmem) (hR : ∀ p, WitFp c.wit V p → c.Rd p)
    (hrd : ∀ q, c.Rd q → (c.m0.dmem.get? q).isSome) (hdi : reg st.data .rdi = c.wit) {r g : Nat} (hr : (reg st.data .rsi).toNat = r) (hg : (reg st.data .rdx).toNat = g) (hb : HasBlock V r g)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ j st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16)] st.data.dmem st'.data.dmem) →
      (∀ i < 12800, WordAt st'.data.dmem (reg st'.data .rax + BitVec.ofNat 64 (8 * i)) 8 (blocksOf V r g i).toNat) → NoWrap (reg st'.data .rax) 102400 → (∀ q, InRange (reg st'.data .rax) 102400 q → c.Rd q) → Goes k s0 M st') :
    Goes k s0 M st := by
  have hS : Fits c 16 := Nat.le_trans (by decide) he.room
  obtain ⟨hpre, hcr, hSi'⟩ := H.run.callPre he H.rsp H.df hS
  have hW : WitAt c.wit V st.data.dmem := witFrame c.wit V c.m0.dmem st.data.dmem hV fun q hq ↦ H.run.rd_get he (hR q hq) (hrd q (hR q hq))
  refine quietG he H hS (P := fun m ↦ (∀ i < 12800, WordAt m.dmem (reg m .rax + BitVec.ofNat 64 (8 * i)) 8 (blocksOf V r g i).toNat) ∧ NoWrap (reg m .rax) 102400 ∧ ∀ q, InRange (reg m .rax) 102400 q → c.Rd q)
    ((Spec.apply (WitLayer.layer_has hpw (Nat.le_refl 16) c.wit V) H.pc ⟨hpre.1, hdi, by rw [hr, hg]; exact hb, hW, fun p hp hw ↦ (he.rd p (hR p hw)).2.1 (he.stk_ret (scratchRet_stk he.frameOk.1 H.rsp hSi' hp)), H.df⟩).mono fun st' ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ?_)
    fun st' a1 a2 a3 a4 ↦ cont st' a1 a2 a3 a4.1 a4.2.1 a4.2.2
  rw [hr, hg] at h3
  refine ⟨h1, h2, h6.1, h6.2, h7, h3, h4, fun q hq ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  exact hR _ (h5 i hi)

/-- **The loop that writes a row**, in the run: the block at `src` is among the witness's bytes, the tables are at `49872`, the row is at `D` in the scratch. -/
theorem padRowG (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (A : AtL k c lines bl sp pf pv σ 4682 st) {src D : BitVec 64} (hsn : NoWrap src 102400) (hsR : ∀ q, InRange src 102400 q → c.Rd q)
    (hrd : ∀ q, c.Rd q → (c.m0.dmem.get? q).isSome) {z : Nat} (hz : z < 2) (hD : D = c.pdb.1 + BitVec.ofNat 64 (38400 * z)) (hpd : 76800 ≤ 8 * c.pdb.2) {blk : ℕ → ℕ} {ms : ℕ → ℕ → ℕ}
    (hsrc : ∀ w < 12800, WordAt st.data.dmem (src + BitVec.ofNat 64 (8 * w)) 8 (blk w)) (htab : ∀ t < 32, ∀ o < 24, ∀ i < 32, WordAt st.data.dmem (c.l + BitVec.ofNat 64 49872 + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (ms t o) i))
    (rbx : reg st.data .rbx = D) (r12 : reg st.data .r12 = c.l + BitVec.ofNat 64 49872 + 240#64) (rax : reg st.data .rax = 0) (r13 : reg st.data .r13 = src + 1984#64)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ 4948 st' → (∀ r, padClob.contains r = false → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, ∀ q, InRange b.1 b.2 q → Keep c σ st.data.dmem q ∧ ¬InRange D 38400 q) → Eff c K [(0, 16), (48, 144), (176, 208), (368, 432), (11472, 12496)] st.data.dmem st'.data.dmem) →
      (∀ w < 4800, WordAt st'.data.dmem (D + BitVec.ofNat 64 (8 * w)) 8 (mapRowM ms blk 0 w)) → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨-, l2, l3, l4⟩ := he.l_ok
  have hl := (rspOf c.m0).isLt
  have hpb : (c.pdb.1, 8 * c.pdb.2) ∈ scratchBlocks c.tb c.pdb := by simp [scratchBlocks]
  have hsub : ∀ q, InRange D 38400 q → InRange c.pdb.1 (8 * c.pdb.2) q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    rw [hD, Prove.add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  have hDo : ∀ q, InRange D 38400 q → InRange c.out 456 q ∨ InRegions (scratchBlocks c.tb c.pdb) q := fun q hq ↦ .inr ⟨_, hpb, hsub q hq⟩
  have hDk : ∀ q, InRange D 38400 q → Keep c σ st.data.dmem q := fun q hq ↦ rs_keep he A.run (out_rs (hDo q hq))
  have hBs : ∀ q, InRange c.l 74480 q → skipK.Stk c.dc q := fun q hq ↦ he.frameOk.1.frame_stk hq
  have hfr : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 74480 → InRange (c.l + BitVec.ofNat 64 o) n q → InRange c.l 74480 q := fun {o n q} h hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    rw [Prove.add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  have e0 : c.l + BitVec.ofNat 64 0 = c.l := BitVec.add_zero _
  have hm : (padMask, [15]) ∈ proveImageAll.tables := by decide +kernel
  obtain ⟨-, k1, k2, k3⟩ := A.run.table_reg he hm (by decide)
  have n0 : NoWrap c.l 12496 := e0 ▸ ToSkip.fr_nw he (o := 0) (n := 12496) (by decide)
  have nt : NoWrap (c.l + BitVec.ofNat 64 49872) 24576 := ToSkip.fr_nw he (by decide)
  have nD : NoWrap D 38400 := by
    obtain ⟨-, hn, -⟩ := (LRun.entry he).frame.2.2.1.2.2 _ (he.live _ (List.mem_append_left _ hpb))
    unfold NoWrap at hn ⊢
    dsimp only at hn
    rw [hD, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have src_rs : ∀ q, InRange src 102400 q → ¬scratchRet c.m0 c.N q ∧ ¬InRegions c.rs q := fun q hq ↦ ⟨(he.rd q (hsR q hq)).2.1, (he.rd q (hsR q hq)).2.2.1⟩
  have a01 : Apart src 102400 c.l 12496 := apart_of_off n0 hsn (by decide) (by decide) fun q h1 h2 ↦ (src_rs q h2).1 (he.stk_ret (hBs q (hfr (o := 0) (by decide) (e0.symm ▸ h1))))
  have a02 : Apart c.l 12496 (c.l + BitVec.ofNat 64 49872) 24576 := by unfold Apart; rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have a03 : Apart D 38400 c.l 12496 := apart_of_off n0 nD (by decide) (by decide) fun q h1 h2 ↦ (hDk q h2).2.2 (hBs q (hfr (o := 0) (by decide) (e0.symm ▸ h1)))
  have a04 : Apart (addrOf padMask) 1 c.l 12496 := apart_of_off n0 k2 (by decide) (by decide) fun q h1 h2 ↦ k3 q h2 (hfr (o := 0) (by decide) (e0.symm ▸ h1))
  have a31 : Apart src 102400 D 38400 := apart_of_off nD hsn (by decide) (by decide) fun q h1 h2 ↦ (src_rs q h2).2 (out_rs (hDo q h1))
  have a32 : Apart (c.l + BitVec.ofNat 64 49872) 24576 D 38400 := apart_of_off nD nt (by decide) (by decide) fun q h1 h2 ↦ (hDk q h1).2.2 (hBs q (hfr (by decide) h2))
  have a34 : Apart (addrOf padMask) 1 D 38400 := apart_of_off nD k2 (by decide) (by decide) fun q h1 h2 ↦ table_ours he A.run hm h2 (.inl (hDo q h1))
  have mt : Mapped st.data.dmem (c.l + BitVec.ofNat 64 49872) 24576 := ToSkip.fr_map he A.run (by decide)
  generalize c.l + BitVec.ofNat 64 49872 = tb at *
  let J : BlkJob := ⟨c.l, src, tb, D, ms, blk⟩
  have W : Value.Win (fun _ ↦ True) (fun _ ↦ True) st.data.dmem (pregs J) [1, 2, 4] := by
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ ?_⟩
    · simp only [pregs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun i hi ↦ by have := ToSkip.fr_map he A.run (o := 0) (n := 12496) (by decide) i hi; rwa [e0] at this, n0, fun _ _ ↦ trivial⟩
      · exact ⟨fun i hi ↦ by rw [A.run.rd_get he (hsR _ (inRange_of_lt _ hi)) (hrd _ (hsR _ (inRange_of_lt _ hi)))]; exact hrd _ (hsR _ (inRange_of_lt _ hi)), hsn, fun _ _ ↦ trivial⟩
      · exact ⟨mt, nt, fun _ _ ↦ trivial⟩
      · exact ⟨fun i hi ↦ (hDk _ (inRange_of_lt _ hi)).1, nD, fun _ _ ↦ trivial⟩
      · exact ⟨k1, k2, fun _ _ ↦ trivial⟩
    · by_cases h : i ∈ [1, 2, 4]
      · exact .inl h
      · refine .inr ⟨fun _ _ ↦ trivial, fun j r' hj hr' ↦ ?_⟩
        rcases i with _ | _ | _ | _ | _ | i
        · cases hi
          rcases j with _ | _ | _ | _ | _ | j
          · exact absurd rfl hj
          · cases hr'; exact Or.symm a01
          · cases hr'; exact a02
          · cases hr'; exact Or.symm a03
          · cases hr'; exact Or.symm a04
          · cases hr'
        · exact absurd (by decide) h
        · exact absurd (by decide) h
        · cases hi
          rcases j with _ | _ | _ | _ | _ | j
          · cases hr'; exact a03
          · cases hr'; exact Or.symm a31
          · cases hr'; exact Or.symm a32
          · exact absurd rfl hj
          · cases hr'; exact Or.symm a34
          · cases hr'
        · exact absurd (by decide) h
        · cases hi
  have hI : PIn J st.data.dmem := ⟨hsrc, htab, by
    have := (A.run.table he hm).1 0 (by decide)
    rw [show addrOf padMask + BitVec.ofNat 64 0 = addrOf padMask from BitVec.add_zero _] at this
    exact this⟩
  refine (Goes.of (pad_rows hp (J := J) FoldGroup.Lift.plain W hI ⟨A.rsp, rbx, r12, by show c.l.toNat % 32 = 16; omega⟩ A.pc rax r13)).bind fun s ⟨hpc, P⟩ ↦ ?_
  have hrs : rspOf s.data = c.l + BitVec.ofNat 64 16 := (P.regs .rsp (by decide)).trans A.rsp
  have hbp : reg s.data .rbp = reg st.data .rbp := P.regs .rbp (by decide)
  have hdf : s.data.df = false := P.df.trans A.df
  have tmp : ∀ q, PTmp J q → ∃ i < 74480, (48 ≤ i ∧ i < 144 ∨ 176 ≤ i ∧ i < 208 ∨ 368 ≤ i ∧ i < 432 ∨ 11472 ≤ i ∧ i < 12496) ∧ q = c.l + BitVec.ofNat 64 i := fun q ⟨i, hi, e⟩ ↦ ⟨i, by omega, hi, e⟩
  have R' : LRun c lines bl sp pf pv σ s.data := A.run.write he P.kept P.same fun q hq ↦ hq.elim (fun h ↦ by obtain ⟨i, hi, -, rfl⟩ := tmp q h; exact .inl (he.stk_scratch (he.frameOk.1.frame_stack hi)))
    fun ⟨i, hi, e⟩ ↦ .inr (.inl (hDo q (e ▸ inRange_of_lt _ hi)))
  have L' : LSt c.dc 16 (KeepBut c σ st.data.dmem (fun _ ↦ False) (InRange D 38400)) [(0, 16), (48, 144), (176, 208), (368, 432), (11472, 12496)] st.data σ s.data := by
    refine ((A.run.lst he A.rsp A.df).sub (X' := KeepBut c σ st.data.dmem (fun _ ↦ False) (InRange D 38400)) fun q hq ↦ hq.1).writesD (D := InRange D 38400) (by decide) hrs hdf hbp P.kept (fun q hq ↦ P.same q fun h ↦ hq (h.imp (fun h ↦ ?_) fun ⟨i, hi, e⟩ ↦ e ▸ inRange_of_lt _ hi))
      (fun q hq ↦ ⟨fun h ↦ h.2.2 hq, (hDk q hq).2.2, (hDk q hq).2.1, (he.rsOff q (out_rs (hDo q hq))).2.2.2.2.2, (hDk q hq).1⟩) fun i hi ho ↦ P.same _ fun h ↦ h.elim (fun h ↦ ?_) fun ⟨i', hi', e⟩ ↦ (hDk _ (inRange_of_lt _ hi')).2.2 (e ▸ he.frameOk.1.frame_stack hi)
    · obtain ⟨i, hi, -, rfl⟩ := tmp q h
      exact inRange_of_lt _ hi
    · obtain ⟨i', hi', h', e⟩ := tmp _ h
      have e := congrArg BitVec.toNat e
      rw [show c.dc.base = c.l from rfl, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e
      rcases h' with h' | h' | h' | h'
      · exact ho (48, 144) (by simp) (by simp only; omega)
      · exact ho (176, 208) (by simp) (by simp only; omega)
      · exact ho (368, 432) (by simp) (by simp only; omega)
      · exact ho (11472, 12496) (by simp) (by simp only; omega)
  refine cont s ⟨⟨hrs, hbp.trans A.rbp, hdf, saved_keep he A.run A.saved L' fun q hq ↦ ours_stk he A.run (.inl (hDo q (hq.resolve_left id))), R'⟩, hpc⟩ P.regs (fun K hK ↦ L'.eff fun b hb q hq ↦ ⟨(hK b hb q hq).1, id, (hK b hb q hq).2⟩) fun w hw ↦ P.word hw

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.padRowG
