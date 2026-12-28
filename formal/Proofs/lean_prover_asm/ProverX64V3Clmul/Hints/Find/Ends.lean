module

public import ProverX64V3Clmul.Hints.Find.Outer
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `GPow::find`'s entry and return

- `entry`: `b0` and `b7` from the entry `m0` with the `GPow` at RDI: the five pushes (`Pushed`),
  the coarse index's registers, and the loop's head `b10` with `d = 0` and `y = x`. The coarse
  index (`coarseOf`) is in memory (`Co.At`) there.
- `exit17`: `b17` from a state with the pushes and the return address in place: the result's flag
  in AL, the pops, `ret` to the caller with the callee-saved registers restored.

`E` is the entry's RSP; the frame is the 88 bytes from `E - 80` (the stack's region 0).
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.GPowFind
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_byteOf)

@[expose] public section

/-- The coarse index of `t` in the blocks `h`. -/
def coarseOf (h : GPowHdr) (t : GPow) : Co :=
  ⟨t.coarse, Nat.log2 t.coarse.slots.size, h.coarse.slots, h.coarse.tags⟩

/-- **The frame of `find` in `d`**, from the entry `m0`: the five callee-saved registers pushed
below the return address, which is kept. -/
structure Pushed (m0 : MachineData) (d : DataMem) : Prop where
  rbx : WordAt d (rspOf m0 - 80#64 + BitVec.ofNat 64 40) 8 (reg m0 .rbx).toNat
  r12 : WordAt d (rspOf m0 - 80#64 + BitVec.ofNat 64 48) 8 (reg m0 .r12).toNat
  r14 : WordAt d (rspOf m0 - 80#64 + BitVec.ofNat 64 56) 8 (reg m0 .r14).toNat
  r15 : WordAt d (rspOf m0 - 80#64 + BitVec.ofNat 64 64) 8 (reg m0 .r15).toNat
  rbp : WordAt d (rspOf m0 - 80#64 + BitVec.ofNat 64 72) 8 (reg m0 .rbp).toNat
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

end

/-! ## Addresses -/

public section

/-- A byte of a region apart from a call's stack, as a number. -/
theorem off_stack {m : MachineData} {n : Nat} {rs : List Region} (hd : Disjoint (stackRegion m n :: rs))
    (hn : n ≤ (rspOf m).toNat) {r : Region} (hr : r ∈ rs) {p : BitVec 64} (hp : InRange r.1 r.2 p) :
    p.toNat < (rspOf m).toNat - n ∨ (rspOf m).toNat + 8 ≤ p.toNat := by
  have hap := List.rel_of_pairwise_cons hd.2 hr
  have hnw := hd.1 r (List.mem_cons_of_mem _ hr)
  unfold Apart stackRegion at hap
  rw [toNat_sub_of_le hn] at hap
  unfold NoWrap at hnw
  rw [inRange_num rfl hnw] at hp
  omega

/-- Two offsets from a base, as one. -/
theorem add_ofNat_add' (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **An `Index` in memory as the probe loops read it**: `t` at `a` in the blocks `hd`, well
formed, its blocks not wrapping around. -/
theorem Co.At.of_indexAt {d : DataMem} {a : BitVec 64} {hd : IndexHdr} {t : Index}
    (hidx : IndexAt d a hd t) (hwf : t.WF) (hsl : NoWrap hd.slots (16 * t.slots.size))
    (htg : NoWrap hd.tags t.slots.size) :
    (⟨t, Nat.log2 t.slots.size, hd.slots, hd.tags⟩ : Co).At d := by
  obtain ⟨e, he0, hn⟩ := hwf.pow
  have hlog : Nat.log2 t.slots.size = e := by rw [hn, Nat.log2_two_pow]
  have he60 : e ≤ 60 := by
    unfold NoWrap at hsl
    have h2 : 2 ^ e ≤ 2 ^ 60 := by rw [← hn]; omega
    exact (Nat.pow_le_pow_iff_right (by decide)).mp h2
  obtain ⟨-, -, -, hsl', hts', htb'⟩ := hidx
  refine ⟨hwf, ?_, ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, hsl, htg⟩
  · show t.slots.size = 2 ^ Nat.log2 t.slots.size
    rw [hlog, hn]
  · show 0 < Nat.log2 t.slots.size
    rw [hlog]; exact he0
  · show Nat.log2 t.slots.size ≤ 60
    rw [hlog]; exact he60
  · dsimp only
    rw [getElem!_pos t.slots i hi]
    exact kword_of_wordAt (hsl' i hi).1
  · dsimp only
    rw [getElem!_pos t.slots i hi]
    exact (hsl' i hi).2
  · have hi' : i < t.tags.toList.length := by simp only [Array.length_toList, hts']; exact hi
    dsimp only
    rw [htb' i hi', getElem!_pos t.tags i (by rw [hts']; exact hi), Array.getElem_toList]

theorem sub80_add {E : BitVec 64} {o : Nat} (h80 : 80 ≤ E.toNat) (ho : o < 88)
    (htop : E.toNat + 8 ≤ 2 ^ 64) :
    (E - 80#64 + BitVec.ofNat 64 o).toNat = E.toNat - 80 + o := by
  rw [toNat_add_of_lt (by rw [show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
    toNat_sub_of_le h80]; omega), show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
    toNat_sub_of_le h80]

end

/-! ## The entry -/

public section

variable [Host] {k : Nat}

/-- The entry's environment: the frame, the `GPow`. -/
abbrev entryEnv (m0 : MachineData) : Env :=
  Env.ofMachine m0 [(rspOf m0 - 80#64, 88), (reg m0 .rdi, gpowBytes)]

/-- **`b0` and `b7`**: from the entry with a `GPow` at RDI, the pushes, the coarse index's
registers, and at the loop's head `b10` with `d = 0`, `y = x`. -/
theorem entry (hp : Placed code k) (hdk : DfKept) {S : Nat} {m0 : MachineData} {h : GPowHdr}
    {t : GPow} (hstk : StackOk m0 (S + 80)) (hdf : m0.df = false)
    (hg : GPowAt m0.dmem (reg m0 .rdi) h t) (hinv : t.Inv) (hamap : Mapped m0.dmem (reg m0 .rdi) gpowBytes)
    (hdis : Disjoint (stackRegion m0 (S + 80) :: (reg m0 .rdi, gpowBytes) :: h.blocks t))
    {R : MachineState → Prop}
    (cont : ∀ st, In k (coarseOf h t) (rspOf m0) (reg m0 .rdx) (reg m0 .rsi) (reg m0 .r13)
      st.data.dmem b10Offset st → (coarseOf h t).At st.data.dmem →
      reg st.data .rdx = BitVec.ofNat 64 0 → reg st.data .r15 = reg m0 .rsi →
      Pushed m0 st.data.dmem → SameOutside m0.dmem st.data.dmem (InRange (rspOf m0 - 40#64) 40) →
      Kept m0.dmem st.data.dmem → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Kraken.label! gpowFindLabel⟩ := by
  obtain ⟨hT, htop, hmap⟩ := hstk
  set E := rspOf m0 with hE
  set a := reg m0 .rdi with ha
  have hstkN : (E - BitVec.ofNat 64 (S + 80)).toNat = E.toNat - (S + 80) := toNat_sub_of_le hT
  have h80 : (E - 80#64).toNat = E.toNat - 80 := toNat_sub_of_le (S := 80) (by omega)
  -- The frame: mapped, apart from the `GPow` and its blocks.
  have hfrmap : Mapped m0.dmem (E - 80#64) 88 := fun i hi ↦ by
    have := hmap (S + i) (by omega)
    rwa [show E - BitVec.ofNat 64 (S + 80) + BitVec.ofNat 64 (S + i) = E - 80#64 + BitVec.ofNat 64 i
      from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [hstkN]; omega), hstkN, toNat_add_of_lt (by rw [h80]; omega), h80]
        omega)] at this
  have hfrnw : NoWrap (E - 80#64) 88 := by unfold NoWrap; rw [h80]; omega
  have hanw : NoWrap a gpowBytes := hdis.1 (a, gpowBytes) (by simp)
  -- Every byte of the `GPow` or of its blocks is off the stack.
  have hoff : ∀ p, InRange a gpowBytes p ∨ InRegions (h.blocks t) p →
      p.toNat < E.toNat - (S + 80) ∨ E.toNat + 8 ≤ p.toNat := by
    rintro p (hp | ⟨r, hr, hp⟩)
    · exact off_stack hdis hT (List.mem_cons_self) hp
    · exact off_stack hdis hT (List.mem_cons_of_mem _ hr) hp
  have hwf : (entryEnv m0).WF := by
    refine Env.wf_of ⟨⟨hfrmap, hfrnw⟩, ⟨hamap, hanw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    have hap := List.rel_of_pairwise_cons hdis.2 (List.mem_cons_self (a := (a, gpowBytes)))
    unfold Apart stackRegion at hap
    rw [hstkN] at hap
    show (E - 80#64).toNat + 88 ≤ a.toNat ∨ a.toNat + gpowBytes ≤ (E - 80#64).toNat
    rw [h80]
    simp only at hap
    omega
  have hm0 : Match (entryEnv m0) entryS m0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf m0 = E - 80#64 + BitVec.ofInt 64 80
      rw [show BitVec.ofInt 64 80 = 80#64 by decide, BitVec.sub_add_cancel]
    · show a = a + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  -- The coarse index's header, in `m0`.
  have hwf' := hinv.coarse_wf
  obtain ⟨e, he0, hn⟩ := hwf'.pow
  set n := t.coarse.slots.size with hndef
  have hlog : Nat.log2 n = e := by rw [hn, Nat.log2_two_pow]
  have hslnw : NoWrap h.coarse.slots (16 * n) :=
    hdis.1 (h.coarse.slots, 16 * n) (by simp [GPowHdr.blocks, IndexHdr.blocks, hndef])
  have htgnw : NoWrap h.coarse.tags n :=
    hdis.1 (h.coarse.tags, n) (by simp [GPowHdr.blocks, IndexHdr.blocks, hndef])
  have he60 : e ≤ 60 := by
    unfold NoWrap at hslnw
    have h2 : 2 ^ e ≤ 2 ^ 60 := by rw [← hn]; omega
    exact (Nat.pow_le_pow_iff_right (by decide)).mp h2
  have hn2 : 2 ≤ n := two_le_of_pow ⟨e, he0, hn⟩
  have hnlt : n < 2 ^ 64 := by unfold NoWrap at hslnw; omega
  obtain ⟨⟨-, hsp, hsl, -⟩, ⟨-, htp, htl, -⟩, -, -, -, -⟩ := hg.2.2.2.2.1
  rw [add_ofNat_add'] at hsp hsl htp htl
  rw [add_ofNat_add'] at htp htl
  have l96 : (entryEnv m0).load 1 96 8 = BitVec.ofNat 64 n := load_of_wordAt hsl
  have l112 : (entryEnv m0).load 1 112 8 = h.coarse.tags := by
    rw [load_of_wordAt htp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l120 : (entryEnv m0).load 1 120 8 = BitVec.ofNat 64 n := load_of_wordAt htl
  -- `b0`.
  have hentry : Kraken.label! gpowFindLabel = Host.addrOf (k + b0Offset) := by
    rw [show gpowFindLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  rw [hentry]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (entryEnv m0) pE.out st.data ∧
      PcOk (entryEnv m0) pE.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 pE.run hwf
    (fun _ h ↦ by rw [pE_exit] at h; cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  obtain ⟨hrsp1, hrbx1, hrcx1, hr81, hr91, hrax1, hr101, hr111, hrsi1, hrdi1, hr131⟩ := pE_regs
  rw [pE_exit] at hpc1
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits, BitVec.setWidth_eq, l96] at hpc1
  have hc : ((BitVec.ofNat 64 n).ult (1#64)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
    simp; omega
  simp only [hc, Bool.not_false, ↓reduceIte] at hpc1
  rw [hp.label label_1_at, label_1_eq] at hpc1
  -- Memory after the pushes.
  have hb0 : (entryEnv m0).regions[0]? = some (E - 80#64, 88) := rfl
  have hk01 : Kept m0.dmem st1.data.dmem := hm1.kept hwf
  have hs01 : SameOutside m0.dmem st1.data.dmem (InRange (E - 40#64) 40) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [pE_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 80 := by
      rcases hw' with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hwr.1, hb0] at hbs
    cases hbs
    rw [inRange_num (toNat_sub_of_le (S := 40) (by omega)) (by omega)]
    rw [h80] at h1 h2
    omega
  have hpush : ∀ o (v : Reg64), o + 8 ≤ 88 →
      (∀ i < 8, findWrite 0 (o + i) pE.out.mem = some (.reg v, i)) →
      WordAt st1.data.dmem (E - 80#64 + BitVec.ofNat 64 o) 8 (reg m0 v).toNat := fun o v ho hw ↦
    wordAt_of_byteOf (hm1.bytesAt_write hb0 ho hw)
  have hpu : Pushed m0 st1.data.dmem :=
    ⟨hpush 40 .rbx (by decide) (by rw [pE_mem]; decide),
      hpush 48 .r12 (by decide) (by rw [pE_mem]; decide),
      hpush 56 .r14 (by decide) (by rw [pE_mem]; decide),
      hpush 64 .r15 (by decide) (by rw [pE_mem]; decide),
      hpush 72 .rbp (by decide) (by rw [pE_mem]; decide),
      fun j hj ↦ hs01 _ fun hin ↦ by
        rw [show rspOf m0 = E from rfl] at hin
        rw [inRange_num (toNat_sub_of_le (S := 40) (by omega)) (by omega),
          toNat_add_of_lt (by omega)] at hin
        omega⟩
  -- The `GPow` stays.
  have hag1 : ∀ p, InRange a gpowBytes p ∨ InRegions (h.blocks t) p →
      st1.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦ hs01 p fun hin ↦ by
    rw [inRange_num (toNat_sub_of_le (S := 40) (by omega)) (by omega)] at hin
    rcases hoff p hp with h' | h' <;> omega
  have hg1 : GPowAt st1.data.dmem a h t := hg.of_agree hag1
  -- The registers after `b0`.
  have r1 : ∀ r v, pE.out.reg r = some v → reg st1.data r = v.eval (entryEnv m0) :=
    fun r v hv ↦ hm1.regs r v hv
  have e_rsp1 : rspOf st1.data = E - 72#64 := (r1 _ _ hrsp1).trans (ptr8 E)
  have e_r91 : reg st1.data .r9 = BitVec.ofNat 64 e := by
    rw [r1 _ _ hr91]
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, l96, hn,
      ctz_pow e (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show e < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show e < 2 ^ 32 by omega),
      show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show e < 2 ^ 6 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e_r111 : reg st1.data .r11 = BitVec.ofNat 64 (n - 1) := by
    rw [r1 _ _ hr111]
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, l96]
    have : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + BitVec.ofNat 64 1 := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
    rw [this, BitVec.add_sub_cancel]
  -- `b7`.
  have hwf7 : (Env.ofMachine st1.data [(a, gpowBytes)]).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hk01 _ (hamap i hi), hanw⟩, trivial⟩
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm7 : Match (Env.ofMachine st1.data [(a, gpowBytes)]) gpS st1.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st1.data .rdi = a + BitVec.ofInt 64 0
    rw [r1 _ _ hrdi1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    show a + BitVec.ofInt 64 0 = a
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st ↦ Match (Env.ofMachine st1.data [(a, gpowBytes)]) p7.out st.data ∧
      PcOk (Env.ofMachine st1.data [(a, gpowBytes)]) p7.exit (Host.addrOf (k + b7Offset + b7.length)) st)
    hk7 p7.run hwf7 (fun _ h ↦ by rw [p7_exit] at h; cases h) hpc1 hm7
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  rw [p7_exit] at hpc2
  simp only [PcOk] at hpc2
  obtain ⟨hr142, hrdx2, hr152, hk2⟩ := p7_regs
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf7 p7_mem
  have r2 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .rsp, .r8, .r9, .r10, .r11, .r13],
      reg st2.data r = reg st1.data r := fun r hr ↦ hm2.regs r _ (hk2 r hr)
  have hsp1 : WordAt st1.data.dmem (a + BitVec.ofNat 64 88) 8 h.coarse.slots.toNat := by
    obtain ⟨⟨-, hsp', -, -⟩, -⟩ := hg1.2.2.2.2.1
    rwa [add_ofNat_add'] at hsp'
  have e_r142 : reg st2.data .r14 = h.coarse.slots := by
    show st2.data.regs.get64 .r14 = _
    rw [hm2.regs _ _ hr142]
    show (Env.ofMachine st1.data [(a, gpowBytes)]).load 0 88 8 = _
    rw [load_of_wordAt hsp1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The coarse index, in memory.
  have hco2 : (coarseOf h t).At st2.data.dmem := by
    rw [hd2]
    exact Co.At.of_indexAt hg1.2.2.2.2.1 hwf' hslnw htgnw
  have hin : In k (coarseOf h t) E (reg m0 .rdx) (reg m0 .rsi) (reg m0 .r13) st2.data.dmem b10Offset st2 := by
    refine ⟨by rw [hpc2, hp.label label_2_at, label_2_eq], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      rfl, by rw [hdf2, hdf1]; exact hdf⟩
    · exact (r2 .rsp (by simp)).trans e_rsp1
    · exact (r2 .rbx (by simp)).trans (r1 _ _ hrbx1)
    · exact (r2 .rcx (by simp)).trans (r1 _ _ hrcx1)
    · exact (r2 .r8 (by simp)).trans (r1 _ _ hr81)
    · rw [r2 .r9 (by simp), e_r91]; simp only [coarseOf]; rw [← hndef, hlog]
    · exact (r2 .r10 (by simp)).trans ((r1 _ _ hr101).trans l112)
    · rw [r2 .r11 (by simp), e_r111]; rfl
    · exact (r2 .rax (by simp)).trans ((r1 _ _ hrax1).trans l120)
    · exact e_r142
    · exact (r2 .rsi (by simp)).trans (r1 _ _ hrsi1)
    · exact (r2 .r13 (by simp)).trans (r1 _ _ hr131)
  refine cont st2 hin hco2 ((hm2.regs _ _ hrdx2).trans rfl)
    ((hm2.regs _ _ hr152).trans (r1 _ _ hrsi1)) (hd2 ▸ hpu) (hd2 ▸ hs01) (hd2 ▸ hk01)


/-! ## The return -/

/-- **`b17`**: the result's flag, `rdx < bound` and AL; the pops and `ret` to the caller, the
callee-saved registers restored. -/
theorem exit17 (hp : Placed code k) (hdk : DfKept) {m0 : MachineData} {R : MachineState → Prop}
    {st : MachineState} (hstk : StackOk m0 80) (hpc : st.pc = Host.addrOf (k + b17Offset))
    (hrsp : rspOf st.data = rspOf m0 - 72#64)
    (hmap : Mapped st.data.dmem (rspOf m0 - 80#64) 88) (hpu : Pushed m0 st.data.dmem)
    (hr13 : reg st.data .r13 = reg m0 .r13)
    (cont : ∀ st', st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m0.regs.get64 r) →
      st'.data.dmem = st.data.dmem → st'.data.df = st.data.df →
      (reg st'.data .rax).setWidth 32 =
        (if (reg st.data .rdx).ult (reg st.data .rbx) && (reg st.data .rax).getLsbD 0 then 1#32
          else 0#32) →
      reg st'.data .rdx = reg st.data .rdx → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set E := rspOf m0 with hE
  have hT : 80 ≤ E.toNat := hstk.1
  have htop : E.toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hwf : (stkEnv E st.data 0).WF :=
    stk_wf ⟨hmap, by unfold NoWrap; rw [toNat_sub_of_le (S := 80) hT]; omega⟩
  have hk17 : b17.IsInfixAt Host.prog (k + b17Offset) := b17_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st' ↦ Match (stkEnv E st.data 0) p17.out st'.data ∧
      PcOk (stkEnv E st.data 0) p17.exit (Host.addrOf (k + b17Offset + b17.length)) st') hk17 p17.run
    hwf (fun _ h ↦ by rw [p17_exit] at h; cases h) hpc (stk_match hrsp)
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf' ↦ ?_
  rw [p17_exit] at hpc'
  simp only [PcOk] at hpc'
  obtain ⟨hrax, hrsp', hrdx, hrbx, hr12, hr14, hr15, hrbp, hr13'⟩ := p17_regs
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf p17_mem
  have hpop : ∀ r o, p17.out.reg r = some (.load 0 o 8) →
      WordAt st.data.dmem (E - 80#64 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat →
      st'.data.regs.get64 r = m0.regs.get64 r := fun r o hr hw ↦ by
    rw [hm'.regs _ _ hr]
    show (stkEnv E st.data 0).load 0 o 8 = _
    rw [load_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine cont st' ?_ ?_ ?_ hd hdf' ?_ ((hm'.regs _ _ hrdx).trans rfl)
  · rw [hpc']
    exact load_ret (F := 80) (rest := []) hstk hpu.ret
  · show st'.data.regs.get64 .rsp = _
    rw [hm'.regs _ _ hrsp']
    show E - 80#64 + BitVec.ofInt 64 88 = E + 8#64
    rw [show BitVec.ofInt 64 88 = 88#64 by decide]
    bv_omega
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hpop _ _ hrbx hpu.rbx
    · exact hpop _ _ hrbp hpu.rbp
    · exact hpop _ _ hr12 hpu.r12
    · exact (hm'.regs _ _ hr13').trans hr13
    · exact hpop _ _ hr14 hpu.r14
    · exact hpop _ _ hr15 hpu.r15
  · show (st'.data.regs.get64 .rax).setWidth 32 = _
    rw [hm'.regs _ _ hrax, flagS_eval]
    rfl
end

end ProverX64V3Clmul.Hints.FindProof
