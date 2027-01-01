module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.Pad
public import ProverAsm.Heavy

/-!
# The pad tail's zeros

`pad_zero`: on the inline path of the pad tail, `memset` is called on the task's chunk of the slice and returns with it zero.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym.Cfg (placed_infix)
open ProverX64V3Clmul.Shim.Drop (wf_of_list loadW and_self_eq0)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs)
open ProverAsm.Commit.X64.Absorb (shl3_apply shr_or_eq_zero div64_apply div32_apply trunc32_apply low32_ne ofNat_ne)

public section

theorem edgeSaved_saved : ∀ r ∈ edgeSaved, calleeSaved r = true := by decide

/-- **One chunk of the inline loop** (1186 to 1226): `pad_zero`, with the registers that the call keeps and the bytes that it writes: the chunk and the
stack below. -/
theorem pad_step [Host] (rt : Runtime) (S : Nat) :
  ∀ k σ st (base : BitVec 64) n t,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 1186) →
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    WordAt st.data.dmem (rspOf st.data + 1344#64) 8 base.toNat →
    WordAt st.data.dmem (rspOf st.data + 1352#64) 8 65536 →
    WordAt st.data.dmem (rspOf st.data + 1360#64) 8 n →
    WordAt st.data.dmem (rspOf st.data + 2192#64) 8 (rspOf st.data + 240#64).toNat →
    WordAt st.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat →
    (reg st.data .rbx).toNat = (n + 65535) / 65536 →
    reg st.data .r14 = rspOf st.data + 2192#64 →
    (reg st.data .r15).toNat = t → reg st.data .rbp = addrOf "memset" →
    65536 * t < n → Mapped st.data.dmem base (8 * n) → NoWrap base (8 * n) →
    (∀ q, InRange base (8 * n) q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) →
    MemsetSpec rt S →
    let dst := base + BitVec.ofNat 64 (8 * (65536 * t))
    let size := 8 * min 65536 (n - 65536 * t)
    Eventually (step1 Host.exe) (fun callee =>
      (callee.pc = Kraken.label! "memset" ∧ rspOf callee.data = rspOf st.data - 8#64 ∧
        retOf callee.data = Host.addrOf (k + 1226) ∧ callee.data.df = false) ∧
      StackOk callee.data S ∧ MemsetPre callee.data ∧
      reg callee.data .rdi = dst ∧ (reg callee.data .rsi).setWidth 8 = (0 : BitVec 8) ∧
      (reg callee.data .rdx).toNat = size ∧
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + 1226) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
          BytesAt st'.data.dmem dst (List.replicate size 0) ∧ UpToScratch S MemsetPost callee.data st'.data) ∧
        (∀ r ∈ edgeSaved, reg st'.data r = reg st.data r) ∧ Kept st.data.dmem st'.data.dmem ∧
        SameOutside st.data.dmem st'.data.dmem fun q => InRange dst size q ∨ scratchRet st.data (S + 8) q)
        callee) st := by
  intro k σ st base n t hp hpc hrt h16 hdf hb hw hn _ hs _ h14 h15 hbp ht hmap hnw hoff hspec dst size
  have hst := hrt.1
  have hnw' : 8 * n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  have h15' : reg st.data .r15 = BitVec.ofNat 64 t := by rw [← h15, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine Eventually.bind (pad_head (t := t) hp hpc h16 hdf hw hn (by omega) hs h14 h15' hbp) fun s1 ⟨I1, hpc1⟩ => ?_
  refine Eventually.bind (pad_div hp (by omega) ht I1 hpc1) fun s2 ⟨I2, hpc2⟩ => ?_
  refine Eventually.bind (pad_args hp hnw' ht h16 hb I2 hpc2) fun s3 ⟨hpc3, hd, hdf3, hr3, hbp3, hdi, hsi, hdx, hsv⟩ => ?_
  have hst3 : StackOk s3.data (S + 8) := StackOk.of_same hst hr3 (by rw [hd]; exact fun _ h => h)
  have hrt3 : RtPre rt (S + 8) σ s3.data := RtPre.of_same (W := fun _ => False) hrt hr3 (by rw [hd]; exact fun _ h => h) (fun q _ => by rw [hd]) (fun _ h => h.elim) fun _ _ _ _ h => h
  refine NativeRustcX64.Eventually.bind (.one (reg_edge hp memset_ok hst3 hbp3 hpc3)) fun c e => .done _ ?_
  have hsz : size < 2 ^ 64 := by omega
  have h0 : 0 < size := by omega
  have ed : reg c.data .rdi = dst := (e.args .rdi (by simp)).trans hdi
  have es : reg c.data .rsi = 0 := (e.args .rsi (by simp)).trans hsi
  have en : (reg c.data .rdx).toNat = size := by
    rw [show reg c.data .rdx = _ from (e.args .rdx (by simp)).trans hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  -- the chunk is a part of the slice
  have hsub : ∀ i < size, dst + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (8 * (65536 * t) + i) := fun i _ => by
    show base + BitVec.ofNat 64 (8 * (65536 * t)) + BitVec.ofNat 64 i = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hle : 8 * (65536 * t) + size ≤ 8 * n := by omega
  have hin : ∀ i < size, InRange base (8 * n) (dst + BitVec.ofNat 64 i) := fun i hi => by
    rw [hsub i hi]
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hso : ∀ i < size, ¬ scratchRet s3.data (S + 8) (dst + BitVec.ofNat 64 i) := fun i hi hx =>
    (hoff _ (hin i hi)).1 (by unfold scratchRet at hx ⊢; rwa [hr3] at hx)
  have hmapd : Mapped s3.data.dmem dst size := fun i hi => by
    rw [hd, hsub i hi]; exact hmap _ (by omega)
  have hnwd : NoWrap dst size := by
    unfold NoWrap at hnw ⊢
    show (base + BitVec.ofNat 64 (8 * (65536 * t))).toNat + size ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpre : MemsetPre c.data := by
    unfold MemsetPre
    rw [ed, en, e.rsp]
    exact ⟨StackOk.mono (e.stack hst3) (Nat.zero_le _), fun i hi => e.kept _ (hmapd i hi), hnwd,
      slot_apart hst3 h0 hnwd hso⟩
  refine ⟨⟨e.pc, by rw [e.rsp, hr3], e.ret, e.df.trans hdf3⟩, e.stack hst3, hpre, ed, by rw [es]; rfl, en, ?_⟩
  refine (e.ret_of hspec ⟨hpre, e.stack hst3, .of_rt (.of_push h16 (by rw [e.rsp, hr3]) (e.df.trans hdf3)) (e.rtPre hrt3) fun q hq => (hoff q (by
      rw [ed, en] at hq
      have h := hin _ hq
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h)).2⟩).mono fun s ⟨h1, h2, h3, h4⟩ => ?_
  obtain ⟨⟨d, ⟨-, h, hso', hsd⟩, hsc⟩, hkp⟩ := id h3
  have hin3 : ∀ q, scratch c.data S q → scratchRet s3.data (S + 8) q := fun q hx => e.scratch_in hst3 (by
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega)
  refine ⟨⟨h1, h2.trans hr3, h4, ?_, h3⟩, fun r hr => ?_, fun q hq => hkp q (e.kept q (by rw [hd]; exact hq)), fun q hq => ?_⟩
  · simp only [ed, es, en] at h
    refine BytesAt.of_same (d := d) h fun i hi => hsc _ fun hx => ?_
    rw [List.length_replicate] at hi
    exact hso i hi (hin3 _ hx)
  · refine ((hsd.1 r (edgeSaved_saved r hr)).trans (e.saved r hr)).trans ?_
    by_cases h' : r = .rbp
    · subst h'
      exact hbp3.trans hbp.symm
    · refine hsv r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h | h | h <;> simp_all
  · have hq3 : ¬ scratchRet s3.data (S + 8) q := fun hx => hq (.inr (by unfold scratchRet at hx ⊢; rwa [hr3] at hx))
    dsimp only at hso'
    rw [ed, en] at hso'
    exact ((hsc q fun hx => hq3 (hin3 q hx)).trans (hso' q fun hx => hq (.inl hx))).trans ((e.get hst3 hq3).trans (by rw [hd]))

/-- **The pad tail's zeros on the inline path** (1186 to 1226): for the task `t` of a slice of `n` words at `base`, the code calls `memset` on
words `65536 * t` to `min (65536 * (t + 1)) n`, and at its return they are zero. The pair that R14 points at is at RSP+2192: its words are RSP+240
and RSP+1344 (`pad_frame` and `pad_enter` in `Sites/Reach`). -/
theorem pad_zero [Host] (rt : Runtime) (S : Nat) :
  ∀ k σ st (base : BitVec 64) n t,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 1186) →
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    WordAt st.data.dmem (rspOf st.data + 1344#64) 8 base.toNat →
    WordAt st.data.dmem (rspOf st.data + 1352#64) 8 65536 →
    WordAt st.data.dmem (rspOf st.data + 1360#64) 8 n →
    WordAt st.data.dmem (rspOf st.data + 2192#64) 8 (rspOf st.data + 240#64).toNat →
    WordAt st.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat →
    (reg st.data .rbx).toNat = (n + 65535) / 65536 →
    reg st.data .r14 = rspOf st.data + 2192#64 →
    (reg st.data .r15).toNat = t → reg st.data .rbp = addrOf "memset" →
    65536 * t < n → Mapped st.data.dmem base (8 * n) → NoWrap base (8 * n) →
    (∀ q, InRange base (8 * n) q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) →
    MemsetSpec rt S →
    let dst := base + BitVec.ofNat 64 (8 * (65536 * t))
    let size := 8 * min 65536 (n - 65536 * t)
    Eventually (step1 Host.exe) (fun callee =>
      (callee.pc = Kraken.label! "memset" ∧ rspOf callee.data = rspOf st.data - 8#64 ∧
        retOf callee.data = Host.addrOf (k + 1226) ∧ callee.data.df = false) ∧
      StackOk callee.data S ∧ MemsetPre callee.data ∧
      reg callee.data .rdi = dst ∧ (reg callee.data .rsi).setWidth 8 = (0 : BitVec 8) ∧
      (reg callee.data .rdx).toNat = size ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 1226) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        BytesAt st'.data.dmem dst (List.replicate size 0) ∧ UpToScratch S MemsetPost callee.data st'.data)
        callee) st := by
  intro k σ st base n t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact (pad_step rt S k σ st base n t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19).mono
    fun _ ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g.mono fun _ hx => hx.1⟩

#guard_axioms pad_step
#guard_axioms pad_zero

end

end ProverX64V3Clmul.Shim.ProveExec.Sites
