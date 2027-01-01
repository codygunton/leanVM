module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.GroupStep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `next` (x86-64): the group's matches

- `s_hits` (`10`): the lowest match's bucket: a key of another length, or `bcmp`. `s_compared` (`11`): the key found (`found`), or the
  next match, or none is left.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable h2 ctrlEmpty bucketAt)
open ProverX64V3Clmul.Pool.Fixups (byteV)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

theorem mul24 (x : BitVec 64) : (x + x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = 24#64 * x := by grind

/-- Two strings with the same bytes are equal. -/
theorem str_eq {a b : String} (h : a.toUTF8.toList = b.toUTF8.toList) : a = b := by
  rw [ProverAsm.Model.Shim.ByteArray.toList_eq, ProverAsm.Model.Shim.ByteArray.toList_eq] at h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

theorem bytesOf_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) : NativeRustcX64.bytesOf d a bs.length = bs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

section
variable [Kraken.Labels] {c : NC} {cur : List Region} {g : Nat → BitVec 64} {E : Env}

/-- The names' `Vec`'s window: entry `i`'s 24 bytes. -/
theorem vec_win {d : DataMem} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat}
    {tm : String → Option Nat} (h : St c cur d hn vn ctrl t tm) {i : Nat} (hi : i < hn.cap.toNat) {B : Cut2} {r : Nat} (hr : r ∈ B.born) :
    c.x.Win cur B r (hn.ptr + BitVec.ofNat 64 (24 * i)) 24 ∧ Mapped d (hn.ptr + BitVec.ofNat 64 (24 * i)) 24 ∧
      NoWrap (hn.ptr + BitVec.ofNat 64 (24 * i)) 24 := by
  have h0 : hn.cap ≠ 0 := fun h ↦ by rw [h] at hi; exact absurd hi (Nat.not_lt_zero _)
  have hm : (hn.ptr, 24 * hn.cap.toNat) ∈ cur := by
    rw [h.eq]
    refine List.mem_append_left _ ?_
    simp only [VecHdr.block, h0, ↓reduceIte]
    exact List.mem_singleton_self _
  have hnw := (h.held.own _ hm).2.1
  have ht := (h.held.pos _ hm).2.2
  simp only at ht
  have hw : Fun.Within (hn.ptr + BitVec.ofNat 64 (24 * i)) 24 (hn.ptr, 24 * hn.cap.toNat) := by
    unfold Fun.Within
    simp only
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨win_blk hm hw hr, Within.mapped hw (h.held.own _ hm).1, Within.noWrap hw hnw⟩

/-- An entry's address. -/
theorem name_eval {i : Sym} {I : Nat} {p : BitVec 64} (hp : E.load 5 8 8 = p) (hi : i.eval E = BitVec.ofNat 64 I) :
    (nameAt i).eval E = p + BitVec.ofNat 64 (24 * I) := by
  simp only [nameAt, Sym.eval, hp, hi, BinOp.apply, low_W64, ext_W64]
  rw [mul24, BitVec.ofNat_mul]

theorem le_eval {a b : Sym} : ((SBool.cmp .ult .W64 a b).or (.cmp .eq .W64 a b)).eval E = decide ((a.eval E).toNat ≤ (b.eval E).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.ult_iff_lt, BitVec.lt_def]
  omega

theorem same_eval : sameS.eval E = decide ((E.regs .rax).setWidth 32 = 0#32) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (E.regs .rax))) = low .W32 (E.regs .rax) by simp [low, ext]]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq]; exact Iff.rfl)

omit [Kraken.Labels] in
theorem HitsP.keep {s : String} {n : Nat} (h : HitsP c g s n) {g' : Nat → BitVec 64} (h42 : g' 42 = g 42) (h43 : g' 43 = g 43)
    (h46 : g' 46 = g 46) {R : Nat} (h44 : g' 44 = BitVec.ofNat 64 R) (h0 : R ≠ 0)
    (hR : Hits c.h.t (c.h.t.probeAt (strFoldHash s) n) s R) : HitsP c g' s n := by
  have e : (g' 44).toNat = R := toNat_of_ofNat h44 (Nat.lt_trans hR.lt (by decide))
  refine ⟨h46.trans h.g46, fun j hj ↦ ?_, e ▸ hR.lt, e ▸ h0, e ▸ hR.sub, e ▸ hR.done⟩
  rw [← h.bytes j hj]
  rcases (by omega : j / 8 = 0 ∨ j / 8 = 1) with h' | h' <;> rw [h']
  · rw [h42]
  · rw [h43]

omit [Kraken.Labels] in
/-- The lowest match left: a full bucket. -/
theorem HitsP.bucket {s : String} {n : Nat} (h : HitsP c g s n) (hr : c.h.t.Rep strFoldHash (nameMap c.names)) :
    hitB c g s n ≤ c.h.t.mask ∧ c.h.t.Full (hitB c g s n) :=
  (h.hits.low hr (c.h.t.probeAt_le _ _) h.nz).2

/-- The bytes of the group, in the ghosts. -/
theorem HitsP.byteV {s : String} {n : Nat} (h : HitsP c E.vars s n) :
    ∀ q < 16, ProverX64V3Clmul.Pool.Fixups.byteV E [.var 42, .var 43] q = (c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + q)).toNat :=
  fun q hq ↦ by
  rw [← h.bytes q hq, byteV_two hq]
  by_cases h8 : q < 8
  · rw [show q / 8 = 0 by omega, ite_eq_left h8]; rfl
  · rw [show q / 8 = 1 by omega, ite_eq_right h8]; rfl

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st st' : MachineState} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {s : String} {n : Nat}

/-- **The bucket's window** at the cuts of the matches. -/
theorem bucket_base (he : c.Entry) (hA : c.x.At k cur A P g st) (hal : A.S.aliases.lookup bucketEndS = some (7, 24))
    (hn : HName c cur g st.data s) (hP : ProbeP c g s n) (hH : HitsP c g s n) :
    (A.envAt k g st.data).base 7 = bucketAt c.h.ctrl 24 (hitB c g s n) := by
  have hst := hn.1.st he
  have h1 := alias_of hA hal
  have hme := match_eval (E := A.envAt k g st.data) (p := .var 46) (m := .var 44) (R := (g 44).toNat) hH.g46
    (by show g 44 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hP.g39 hst.maskLt
  have h2 := (bucket_eval hme hP.g38).1
  exact (BitVec.add_left_inj (24#64)).mp (h1.symm.trans h2)

/-- **The lowest match is another key's**: the next match, or none. -/
theorem miss (he : c.Entry) (hA : c.x.At k cur A P g st) (hrs : A.rs = baseRs ++ [(61, 24)]) (h0 : c.h.t.mask ≠ 0)
    (hn : HName c cur g st.data s) (hP : ProbeP c g s n) (hH : HitsP c g s n) (hk : c.h.t.key (hitB c g s n) ≠ s)
    (hpc : (lastS.eval (A.envAt k g st.data) = false ∧ st'.pc = Host.addrOf (k + hits.i) ∧
        ∃ S, Match (A.envAt k g st.data) S st'.data ∧ edgeOk2 σNextHit A hits 7 S lim0 = true) ∨
      (lastS.eval (A.envAt k g st.data) = true ∧ (isZ32 (emptyT (.var 42) (.var 43))).eval (A.envAt k g st.data) = false ∧
        st'.pc = Host.addrOf (k + absent.i) ∧ ∃ S, Match (A.envAt k g st.data) S st'.data ∧ edgeOk2 [] A absent 7 S lim0 = true) ∨
      (lastS.eval (A.envAt k g st.data) = true ∧ (isZ32 (emptyT (.var 42) (.var 43))).eval (A.envAt k g st.data) = true ∧
        st'.pc = Host.addrOf (k + group.i) ∧ ∃ S, Match (A.envAt k g st.data) S st'.data ∧
        edgeOk2 (σNextGroup (.var 46)) A group 7 S lim0 = true)) :
    ∃ j' g', c.x.At k cur (node j') (fact c cur j') g' st' ∧ μ j' g' st'.data < μ 10 g st.data ∧ μ j' g' st'.data < μ 11 g st.data := by
  have hst := hn.1.st he
  have hlt := hst.maskLt
  have hpos := c.h.t.probeAt_le (strFoldHash s) n
  have e44 : (A.envAt k g st.data).vars 44 = BitVec.ofNat 64 (g 44).toNat := by
    show g 44 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : 1 ≤ (g 44).toNat := Nat.pos_of_ne_zero hH.nz
  have hN := hH.hits.next hH.nz hk
  have hla := last_eval e44 h1 hH.left
  have hEm := empty_bits (E := A.envAt k g st.data) hH.byteV
  rcases hpc with ⟨hl, hpc, S, hm, hok⟩ | ⟨hl, hE, hpc, S, hm, hok⟩ | ⟨hl, hE, hpc, S, hm, hok⟩
  · have hnz := of_decide_eq_false (hla.symm.trans hl)
    have hσ : ∀ j < 44, gOf σNextHit (A.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 44) (by decide) hj _
    have hn' := hn.leaf hA hrs hm (edgeOk2_within hok) (g' := gOf σNextHit (A.envAt k g st.data)) fun j hj ↦ hσ j (by omega)
    have hst' := hn'.1.st he
    have e44' : gOf σNextHit (A.envAt k g st.data) 44 = BitVec.ofNat 64 ((g 44).toNat &&& ((g 44).toNat - 1)) := clr_eval e44 h1 hH.left
    have hH' := hH.keep (hσ 42 (by decide)) (hσ 43 (by decide)) (g' := gOf σNextHit (A.envAt k g st.data)) rfl e44' hnz hN
    have et := toNat_of_ofNat e44' (Nat.lt_trans hN.lt (by decide))
    have hP' := hP.keep (g' := gOf σNextHit (A.envAt k g st.data)) (fun j hj ↦ hσ j (by omega)) rfl
    have hme := match_eval (E := A.envAt k g st.data) (p := .var 46) (m := nextHitT) hH.g46 e44' hP.g39 hlt
    have hbe := bucket_eval hme hP.g38
    obtain ⟨hIm, -⟩ := hH'.bucket hst.rep
    have hI : hitB c (gOf σNextHit (A.envAt k g st.data)) s n =
        (c.h.t.probeAt (strFoldHash s) n + lowB ((g 44).toNat &&& ((g 44).toNat - 1))) &&& c.h.t.mask := by unfold hitB; rw [et]
    rw [hI] at hIm
    obtain ⟨hbm, hNb, -⟩ := hst'.blk h0
    have hw := hNb.bk_in (k := 0) (n := 24) hIm (by decide)
    rw [BitVec.add_zero] at hw
    have e61 : gOf σNextHit (A.envAt k g st.data) 61 = bucketAt c.h.ctrl 24 _ := hbe.2
    have hlt' : (gOf σNextHit (A.envAt k g st.data) 44).toNat < (g 44).toNat := by
      rw [et]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    refine ⟨10, _, step1 (B := hits) (P' := fact c cur 10) he rfl (by decide) rfl (al := [(bucketEndS, 7, 24)]) rfl hA hm hpc
      hok hn'.1.base.bg hn'.1.held.own (by decide) (e61 ▸ win_blk hbm hw (by decide))
      (e61 ▸ Within.mapped hw (hst'.held.own _ hbm).1) (e61 ▸ Within.noWrap hw (hst'.held.own _ hbm).2.1) (fun q hq ↦ ?_)
      ⟨s, n, hn', hP', h0, hH'⟩, μ_match rfl hlt' hH.left⟩
    obtain rfl := List.mem_singleton.mp hq
    rw [base7 (B := hits) (gh := 61) (n := 24) (tl := []) rfl, e61]
    exact hbe.1
  · have hz := of_decide_eq_true (hla.symm.trans hl)
    rw [hz] at hN
    rw [← Bool.not_eq_true, hEm] at hE
    obtain ⟨g', h⟩ := at_absent he hA hrs hm hpc hok hn hP (hN.noKey hst.rep hpos) hE
    exact ⟨13, g', h, μ_absent.2.2⟩
  · have hz := of_decide_eq_true (hla.symm.trans hl)
    rw [hz] at hN
    rw [hEm] at hE
    obtain ⟨g', h, hw⟩ := at_group he hA hrs hm hpc hok h0 hH.g46 hn hP (hN.noKey hst.rep hpos) hE
    exact ⟨8, g', h, (μ_group hw).2⟩

/-- **The matches left** (`10`). -/
theorem s_hits (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code k) (hA : c.x.At k cur (node 10) (fact c cur 10) g st) :
    Goal rt k c cur 10 g st := by
  replace hA : c.x.At k cur hits (fact c cur 10) g st := hA
  obtain ⟨s, n, hn, hP, h0, hH⟩ := hA.at2.p
  have hst := hn.1.st he
  have h7 := bucket_base he hA (by decide) hn hP hH
  obtain ⟨hIm, hIf⟩ := hH.bucket hst.rep
  obtain ⟨p, w1, w2, -, hpb, hpn, hpr⟩ := bucket_facts he hst hIm hIf
  obtain ⟨hslt, h32, hsr, hsn⟩ := hn.size
  have hklt : (c.h.t.key (hitB c g s n)).utf8ByteSize < 2 ^ 64 := Nat.lt_of_lt_of_le (word_lt w2) (by decide)
  have l0 : (hits.envAt k g st.data).load 7 0 8 = p := load_wordAt' (by rw [h7, BitVec.add_zero]; exact w1)
  have l8 : (hits.envAt k g st.data).load 7 8 8 = BitVec.ofNat 64 (c.h.t.key (hitB c g s n)).utf8ByteSize := load_word (by rw [h7]; exact w2)
  have hC : ((SBool.cmp .eq .W64 (.load 7 8 8) (.var 32)).not).eval (hits.envAt k g st.data) =
      !decide ((c.h.t.key (hitB c g s n)).utf8ByteSize = s.utf8ByteSize) := by
    rw [eval_not, eval_cmpEq]
    congr 1
    refine decide_eq_decide.mpr ?_
    show (hits.envAt k g st.data).load 7 8 8 = g 32 ↔ _
    rw [l8, h32]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [toNat_of_ofNat rfl hklt, toNat_of_ofNat rfl hslt] at this
  have hne : ((SBool.cmp .eq .W64 (.load 7 8 8) (.var 32)).not).eval (hits.envAt k g st.data) = true → c.h.t.key (hitB c g s n) ≠ s :=
    fun h hk ↦ by rw [hC, hk] at h; simp at h
  have fin : ∀ {st' : MachineState}, (∃ j' g', c.x.At k cur (node j') (fact c cur j') g' st' ∧ μ j' g' st'.data < μ 10 g st.data ∧
      μ j' g' st'.data < μ 11 g st.data) → Eventually (c.x.tr rt cur) (fun st' ↦ Ret c cur st' ∨ ∃ j' g',
        c.x.At k cur (node j') (fact c cur j') g' st' ∧ μ j' g' st'.data < μ 10 g st.data) st' :=
    fun ⟨j', g', h1, h2, _⟩ ↦ .done _ (.inr ⟨j', g', h1, h2⟩)
  refine hA.walk hp vHits ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hl := hc.1
    simp only at hl
    rw [eval_not, Bool.not_eq_true'] at hl
    exact fin (miss he hA rfl h0 hn hP hH (hne hc.2.1) (.inl ⟨hl, hpc, _, hm, ok_hits.1⟩))
  · have hl := hc.2.1
    have hE := hc.1
    simp only at hl hE
    rw [eval_not, Bool.not_eq_false'] at hl
    rw [eval_not, Bool.not_eq_true'] at hE
    exact fin (miss he hA rfl h0 hn hP hH (hne hc.2.2.1) (.inr (.inl ⟨hl, hE, hpc, _, hm, ok_hits.2.1⟩)))
  · have hl := hc.2.1
    have hE := hc.1
    simp only at hl hE
    rw [eval_not, Bool.not_eq_false'] at hl hE
    exact fin (miss he hA rfl h0 hn hP hH (hne hc.2.2.1) (.inr (.inr ⟨hl, hE, hpc, _, hm, ok_hits.2.2.1⟩)))
  · -- `bcmp`
    have hsz := hC.symm.trans hc.1
    rw [Bool.not_eq_false', decide_eq_true_eq] at hsz
    have hok := ok_hits.2.2.2
    obtain ⟨r1, r2, r3, r4⟩ := call_hits
    have hsp : rspOf st'.data = c.x.base := by
      have := hm.regs .rsp _ r1
      rw [show (Sym.ptr 0 0).eval (hits.envAt k g st.data) = (hits.envAt k g st.data).base 0 + BitVec.ofInt 64 0 from rfl,
        Env.base_eq (base_at (B := hits) (more := [(61, 24)]) rfl hn.1.base.bg k st.data (r := 0) (by decide) rfl)] at this
      exact this.trans (BitVec.add_zero _)
    have e1 : reg st'.data .rdi = p := (hm.regs .rdi _ r2).trans l0
    have e2 : reg st'.data .rsi = g 31 := hm.regs .rsi _ r3
    have e3 : (reg st'.data .rdx).toNat = s.utf8ByteSize := by
      rw [show reg st'.data .rdx = g 32 from hm.regs .rdx _ r4]
      exact toNat_of_ofNat h32 hslt
    obtain ⟨hs1, hk1⟩ := leaf0 hA (mA := [(61, 24)]) rfl hn.1.base.bg hm (callOk2_within hok)
    obtain ⟨hso, hsr'⟩ := (NC.ok he).stack hsp (show 0 < frameSize by decide) fun q hq hmq ↦ hk1 _ (hA.mapped hq hmq)
    have hR1 : ∀ q, c.R q → st'.data.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦
      (hs1.seen he hn.1.held.own q (.inl (.inl hq))).trans (hn.1.reads he q hq)
    have hb1 : BytesAt st'.data.dmem p (c.h.t.key (hitB c g s n)).toUTF8.toList := fun i hi ↦ by
      have hi' : i < (c.h.t.key (hitB c g s n)).utf8ByteSize := by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hi
      rw [hs1.seen he hn.1.held.own _ (.inl (.inl (hpr i hi')))]
      exact hpb i hi
    obtain ⟨hph, i0, j0, x0, hh0, hnm⟩ := id hn
    have hb2 : BytesAt st'.data.dmem (g 31) s.toUTF8.toList := fun i hi ↦ by
      have hi' : i < s.utf8ByteSize := by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hi
      rw [hR1 _ (he.names _ (hsr i hi'))]
      exact hnm.bytes i hi
    refine .step _ (RetOf (fun m m' ↦ BcmpPost c.S m m' ∧ m'.df = false) st'.data) (.inr (.inr (.inr (.inr
      ⟨c.S, hbud, hpc.1, ⟨hso, ?_, ?_, ?_, ?_⟩, (by have hsp1 : rspOf _ = rspOf c.m0 - BitVec.ofNat 64 frameSize := hsp; call_rule hm.df.trans hph.base.df), ?_, ?_, fun _ h ↦ h⟩)))) fun st2 ⟨q1, q2, ⟨q3, q4, q5⟩, q6⟩ ↦ ?_
    · rw [e1, e3, ← hsz]; exact mapped_read he hR1 hpr
    · rw [e2, e3]; exact mapped_read he hR1 fun i hi ↦ he.names _ (hsr i hi)
    · rw [e1, e3, ← hsz]; exact hpn
    · rw [e2, e3]; exact hsn
    · rintro q (hq | hq | hq)
      · rw [e1, e3, ← hsz] at hq
        obtain ⟨i, hi, rfl⟩ := at_off hq
        exact .inl (hpr i hi)
      · rw [e2, e3] at hq
        obtain ⟨i, hi, rfl⟩ := at_off hq
        exact .inl (he.names _ (hsr i hi))
      · exact .inr (.inr (.inl (hsr' q hq)))
    · exact fun q hq ↦ .inr (.inl (hsr' q (ProverAsm.Runtime.BarFix.toRet hq)))
    · -- the return
      have hlow : ∀ q, scratch st'.data c.S q → c.x.Low q := fun q hq ↦ ((NC.ok he).low hsp q).mp hq
      have hs2 : SameOutside st'.data.dmem st2.data.dmem c.x.Low := q4.mono hlow
      have hs : SameBut c cur st.data.dmem st2.data.dmem := fun q h1 h2 h3 h4 ↦ (hs2 q h4).trans (hs1 q h1 h2 h3 h4)
      have hg : ∀ j, gC [] [] [] (hits.envAt k g st.data) st2.data j = g j := fun _ ↦ rfl
      have hbg : BaseG c (gC [] [] [] (hits.envAt k g st.data) st2.data) := hph.base.bg.keep fun j _ ↦ hg j
      have hn2 : HName c cur (gC [] [] [] (hits.envAt k g st.data) st2.data) st2.data s :=
        ⟨⟨⟨q6, hbg⟩, hph.eq, hph.same.trans hs, hph.held.kept fun q hq ↦ q5.2 q (hk1 q hq)⟩, i0, j0, x0, hh0.keep fun j _ _ ↦ hg j,
          hnm.keep rfl rfl⟩
      have hcmp : (reg st2.data .rax).setWidth 32 = 0#32 ↔ c.h.t.key (hitB c g s n) = s := by
        rw [show (0#32 : BitVec 32) = 0 from rfl, q3, e1, e2, e3]
        have b1 := bytesOf_eq hb1
        have b2 := bytesOf_eq hb2
        rw [ProverAsm.Model.Shim.length_toUTF8_toList] at b1 b2
        have b1' : NativeRustcX64.bytesOf st'.data.dmem p s.utf8ByteSize = (c.h.t.key (hitB c g s n)).toUTF8.toList := by
          rw [← hsz]; exact b1
        have b2' : NativeRustcX64.bytesOf st'.data.dmem (g 31) s.utf8ByteSize = s.toUTF8.toList := b2
        rw [b1', b2']
        exact ⟨str_eq, fun h ↦ by rw [h]⟩
      have hAt : c.x.At k cur compared (fact c cur 11) (gC [] [] [] (hits.envAt k g st.data) st2.data) st2 := by
        refine hA.quiet hm (B := compared) rfl hok (by decide) (q1.trans hpc.2) q2 q5.1 hs2 q5.2 (fun r b n' hr i hi hl ↦ ?_)
          (fun r b n' hr ↦ hA.inn r b n' hr) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
          ⟨s, n, hn2, hP.keep (fun _ _ ↦ rfl) rfl, h0, hH, hcmp⟩
        · have hr' : (hits.regions g)[r]? = some (b, n') := hr
          by_cases h7' : r < 7
          · rw [regions_base (B := hits) (more := [(61, 24)]) rfl hph.base.bg h7'] at hr'
            exact ((base_clean he r b n' hr').1.2.2 i hi).2 hl
          · rw [regions_tail (B := hits) (more := [(61, 24)]) rfl g (by omega)] at hr'
            obtain ⟨⟨gh, n1⟩, hr1, hr2⟩ := Option.map_eq_some_iff.mp hr'
            have h61 : r = 7 := by
              have := (List.getElem?_eq_some_iff.mp hr1).1
              simp at this
              omega
            subst h61
            cases hr1
            cases hr2
            have hb61 : g 61 = bucketAt c.h.ctrl 24 (hitB c g s n) := by
              rw [← h7, base7 (B := hits) (gh := 61) (n := 24) (tl := []) rfl]
            obtain ⟨hbm, hNb, -⟩ := hst.blk h0
            have hw := hNb.bk_in (k := i) (n := 1) hIm (by omega)
            have hby := hw.byte (i := 0) (by decide)
            rw [BitVec.add_zero] at hby
            refine (hst.held.own _ hbm).2.2 _ (hb61 ▸ hby) (.inr (.inr (.inl ?_)))
            unfold Fun.Low InRange at hl
            unfold scratchRet InRange
            have hS : c.x.S < c.x.S + c.x.F + 8 := by omega
            exact Nat.lt_trans hl hS
        · rcases List.mem_append.mp (show q ∈ capAliases ++ [(bucketEndS, 7, 24)] from hq) with hq | hq
          · exact cap_alias (B := compared) (more := [(61, 24)]) rfl hbg k _ q hq
          · obtain rfl := List.mem_singleton.mp hq
            exact alias_of hA (x := bucketEndS) (o := 24) (by decide)
        · exact align_ok he (base_at (B := compared) (more := [(61, 24)]) rfl hbg k _ (r := 0) (by decide) rfl)
            (base_at (B := compared) (more := [(61, 24)]) rfl hbg k _ (r := 2) (by decide) rfl) q hq
      exact Goal.to (j' := 11) hAt (μ_cmp rfl rfl)

/-- **After `bcmp`** (`11`). -/
theorem s_compared (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 11) (fact c cur 11) g st) : Goal rt k c cur 11 g st := by
  replace hA : c.x.At k cur compared (fact c cur 11) g st := hA
  obtain ⟨s, n, hn, hP, h0, hH, hcmp⟩ := hA.at2.p
  have hst := hn.1.st he
  have h7 := bucket_base he hA (by decide) hn hP hH
  obtain ⟨hIm, hIf⟩ := hH.bucket hst.rep
  obtain ⟨p, -, -, w3, -⟩ := bucket_facts he hst hIm hIf
  have hv := hst.rep.full _ hIm hIf
  obtain ⟨hvlt, -⟩ := nameMap_some hv
  have hnl : c.names.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) he.fits
  have b5 := Env.base_eq (base_at (B := compared) (more := [(61, 24)]) rfl hn.1.base.bg k st.data (r := 5) (by decide) rfl)
  have lv : (compared.envAt k g st.data).load 7 16 4 = BitVec.ofNat 64 (c.h.t.val (hitB c g s n)) := load_word (by rw [h7]; exact w3)
  have ll : (compared.envAt k g st.data).load 5 16 8 = BitVec.ofNat 64 c.names.length := load_word (by rw [b5]; exact hst.vec.1.2.2.1)
  have lp : (compared.envAt k g st.data).load 5 8 8 = c.h.hn.ptr := load_wordAt' (by rw [b5]; exact hst.vec.1.2.1)
  have hS : sameS.eval (compared.envAt k g st.data) = decide (c.h.t.key (hitB c g s n) = s) := by
    rw [same_eval]
    exact decide_eq_decide.mpr hcmp
  have hle : ((SBool.cmp .ult .W64 (.load 5 16 8) (.load 7 16 4)).or (.cmp .eq .W64 (.load 5 16 8) (.load 7 16 4))).eval
      (compared.envAt k g st.data) = false := by
    rw [le_eval, decide_eq_false_iff_not]
    show ¬ ((compared.envAt k g st.data).load 5 16 8).toNat ≤ ((compared.envAt k g st.data).load 7 16 4).toNat
    rw [ll, lv, toNat_of_ofNat rfl (by omega), toNat_of_ofNat rfl (by omega)]
    omega
  have fin : ∀ {st' : MachineState}, (∃ j' g', c.x.At k cur (node j') (fact c cur j') g' st' ∧ μ j' g' st'.data < μ 10 g st.data ∧
      μ j' g' st'.data < μ 11 g st.data) → Eventually (c.x.tr rt cur) (fun st' ↦ Ret c cur st' ∨ ∃ j' g',
        c.x.At k cur (node j') (fact c cur j') g' st' ∧ μ j' g' st'.data < μ 11 g st.data) st' :=
    fun ⟨j', g', h1, _, h2⟩ ↦ .done _ (.inr ⟨j', g', h1, h2⟩)
  refine hA.walk hp vCompared ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (hle.symm.trans hc.1) (by decide)
  · -- the name is there
    have hk := of_decide_eq_true (hS.symm.trans hc.2.1)
    have hσ : ∀ j < 48, gOf σFound (compared.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 48) (by decide) hj _
    have hn' := hn.leaf hA (mA := [(61, 24)]) rfl hm (edgeOk2_within ok_compared.1) (g' := gOf σFound (compared.envAt k g st.data))
      fun j hj ↦ hσ j (by omega)
    have hst' := hn'.1.st he
    obtain ⟨hph', i, j, x, hh, hnm⟩ := id hn'
    have e48 : gOf σFound (compared.envAt k g st.data) 48 = BitVec.ofNat 64 (c.h.t.val (hitB c g s n)) := lv
    have t48 := toNat_of_ofNat e48 (by omega)
    have e62 : gOf σFound (compared.envAt k g st.data) 62 = c.h.hn.ptr + BitVec.ofNat 64 (24 * c.h.t.val (hitB c g s n)) :=
      name_eval (E := compared.envAt k g st.data) lp lv
    obtain ⟨u1, u2, u3⟩ := vec_win hst' (i := c.h.t.val (hitB c g s n)) (Nat.lt_of_lt_of_le hvlt hst.vec.1.2.2.2) (B := found) (r := 7)
      (by decide)
    have hpc : st'.pc = Host.addrOf (k + found.i) := hpc
    refine Goal.to (j' := 12) (step1 (B := found) (P' := fact c cur 12) he rfl (by decide) rfl (al := [(nameAt (.var 48), 7, 0)]) rfl hA hm
      hpc ok_compared.1 hn'.1.base.bg hn'.1.held.own (by decide) (e62 ▸ u1) (e62 ▸ u2) (e62 ▸ u3) (fun q hq ↦ ?_)
      ⟨c.h.hn, c.names, c.h.ctrl, c.h.t, hph'.base, ⟨i, j, x, hh, ?_⟩, by rw [t48]; exact hvlt, fun y hy ↦ ?_, hst'⟩) μ_found
    · obtain rfl := List.mem_singleton.mp hq
      rw [base7 (B := found) (gh := 62) (n := 24) (tl := []) rfl, e62]
      have b5' := Env.base_eq (base_at (B := found) (more := [(62, 24)]) rfl hn'.1.base.bg k st'.data (r := 5) (by decide) rfl)
      rw [name_eval (E := found.envAt k (gOf σFound (compared.envAt k g st.data)) st'.data) (i := .var 48)
        (load_wordAt' (by rw [b5']; exact hst'.vec.1.2.1)) e48]
      exact (BitVec.add_zero _).symm
    · rw [t48]
      exact numberOne_found hnm.hs ((congrArg (nameMap c.names) hk).symm.trans hv)
    · have h1 := he.pops y hy
      have h2 : c.toNextArgs.rem.length ≠ 0 := by rw [show c.toNextArgs.rem = _ from hh.rem]; simp
      omega
  · have hl := hc.1
    simp only at hl
    rw [eval_not, Bool.not_eq_true'] at hl
    exact fin (miss he hA rfl h0 hn hP hH (of_decide_eq_false (hS.symm.trans hc.2.1)) (.inl ⟨hl, hpc, _, hm, ok_compared.2.1⟩))
  · have hl := hc.2.1
    have hE := hc.1
    simp only at hl hE
    rw [eval_not, Bool.not_eq_false'] at hl
    rw [eval_not, Bool.not_eq_true'] at hE
    exact fin (miss he hA rfl h0 hn hP hH (of_decide_eq_false (hS.symm.trans hc.2.2.1)) (.inr (.inl ⟨hl, hE, hpc, _, hm, ok_compared.2.2.1⟩)))
  · have hl := hc.2.1
    have hE := hc.1
    simp only at hl hE
    rw [eval_not, Bool.not_eq_false'] at hl hE
    exact fin (miss he hA rfl h0 hn hP hH (of_decide_eq_false (hS.symm.trans hc.2.2.1)) (.inr (.inr ⟨hl, hE, hpc, _, hm, ok_compared.2.2.2⟩)))

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
