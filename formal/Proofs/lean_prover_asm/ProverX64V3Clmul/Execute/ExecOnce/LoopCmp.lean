module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Execute.ExecOnce.LoopClr
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): two names compared (`bcmp`, 543 to 551)

- `bcmp_ret`: `bcmp` on two strings of one length, from a cut whose windows lie in the function's blocks, to the cut
  after it: the result's low half is zero exactly when the strings are equal, everything the steps keep is kept;
- `TabEnt`: the table's entries, each key's bytes at a fixed place;
- `c543_call`: the bucket's key, as long as the name, compared with it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **The entries of `stream_of`**: a full bucket's `&str`, its bytes at `q`, and its id. -/
def TabEnt (M : DataMem → Prop) (ctrl : BitVec 64) (t : HashTable.RawTable String Nat) : Prop :=
  ∀ i ≤ t.mask, t.Full i → ∃ q : BitVec 64, NoWrap q (t.key i).utf8ByteSize ∧ ∀ d, M d →
    WordAt d (HashTable.bucketAt ctrl 24 i) 8 q.toNat ∧
    WordAt d (HashTable.bucketAt ctrl 24 i + BitVec.ofNat 64 8) 8 (t.key i).utf8ByteSize ∧
    WordAt d (HashTable.bucketAt ctrl 24 i + BitVec.ofNat 64 16) 4 (t.val i) ∧
    BytesAt d q (t.key i).toUTF8.toList

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState}

/-- A held byte is off `bcmp`'s stack. -/
theorem held_scratch (he : Entry c) {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' bl d)
    (hd : rspOf d = c.fr.base) {a : BitVec 64} (ha : Held c bl a) : ¬ scratch d c.S a := by
  intro h
  rcases ha with ⟨X, hX, hin⟩ | ⟨b, n, hb, hin⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact he.ok.not_scratchRet_of_heapish (hrt.heapish hX i hi) (he.ok.scratch_sub hd (scratchRet_of_scratch' h))
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact (he.ok.clean_of_area hb).2.2 i hi (he.ok.scratch_out hd h)

/-- **`bcmp`'s call and return** on two strings of one length: the result in ghost `z`. -/
theorem bcmp_ret (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpecDf c.S) {A B : Cut2}
    {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA) (hrsB : B.rs = rs2 ++ mA) (hlb : A.labels = labels2)
    (hdA : A.dirty = lim0) (hdB : B.dirty = lim0) (hbA : A.bounds = frameAl) (hbB : B.bounds = frameAl) {z q : Nat}
    (hz : 53 ≤ z) (hz' : z ≠ 156) (hq : 12 + mA.length ≤ q) {S : SState}
    (hok : callOk2 [] [(.rax, z)] [] A B q S lim0 [] [] = true)
    (hal : ∀ (g' : Nat → BitVec 64) (d : MachineData), (∀ j, j ≠ z → g' j = g j) → ∀ a ∈ B.aliases,
      a.1.eval (B.envAt k g' d) = (B.envAt k g' d).base a.2.1 + BitVec.ofInt 64 a.2.2)
    (hwin : ∀ r b n, 12 ≤ r → (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, c.fr.Heapish (b + BitVec.ofNat 64 i) ∨ Held c bl (b + BitVec.ofNat 64 i))
    (hM : HeldM c bl M) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st)
    (hP : PAft c g0 bl M g st.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "bcmp" B.i)) {s1 s2 : String} {a1 a2 : BitVec 64}
    (hdi : reg st1.data .rdi = a1) (hsi : reg st1.data .rsi = a2)
    (hdx : (reg st1.data .rdx).toNat = s1.utf8ByteSize) (hlen : s1.utf8ByteSize = s2.utf8ByteSize)
    (hw1 : NoWrap a1 s1.utf8ByteSize) (hw2 : NoWrap a2 s2.utf8ByteSize)
    (hb1 : BytesAt st1.data.dmem a1 s1.toUTF8.toList) (hb2 : BytesAt st1.data.dmem a2 s2.toUTF8.toList) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, j ≠ z → g' j = g j) ∧
      ((g' z).setWidth 32 = 0 ↔ s1 = s2) ∧ AtD k c D B (PAft c g0 bl M) g' st') st1 := by
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hrsA.trans (List.append_assoc _ _ _)
  have hrs' : B.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hrsB.trans (List.append_assoc _ _ _)
  have hW := callOk2_within hok
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region0 hrs hA), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hL : PAft c g0 bl M g st1.data := hP.leaf he hrs hA hM hm hW fun _ _ ↦ rfl
  obtain ⟨σ', hrt1⟩ := hL.rt
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
  have hmp : ∀ {a : BitVec 64} {s : String}, BytesAt st1.data.dmem a s.toUTF8.toList →
      Mapped st1.data.dmem a s.utf8ByteSize := fun {a s} hb i hi ↦ by
    rw [hb i (by rw [utf8_len]; exact hi)]
    rfl
  have hbs : ∀ {a : BitVec 64} {s : String}, BytesAt st1.data.dmem a s.toUTF8.toList →
      NativeRustcX64.bytesOf st1.data.dmem a s.utf8ByteSize = s.toUTF8.toList := fun {a s} hb ↦ by
    rw [← utf8_len, bytesOf_of_bytesAt hb]
  have hPc : BcmpPre c.S st1.data := by
    refine ⟨hpre.1, ?_, ?_, ?_, ?_⟩
    · rw [hdi, hdx]
      exact hmp hb1
    · rw [hsi, hdx, hlen]
      exact hmp hb2
    · rw [hdi, hdx]
      exact hw1
    · rw [hsi, hdx, hlen]
      exact hw2
  have hgz : ∀ d2, gC [] [(.rax, z)] [] (A.envAt k g st.data) d2 z = d2.regs.get64 .rax := fun d2 ↦ by
    unfold gC
    rw [List.find?_cons_of_pos (by simp)]
  have hgo : ∀ d2 j, j ≠ z → gC [] [(.rax, z)] [] (A.envAt k g st.data) d2 j = g j := fun d2 j hj ↦ by
    unfold gC
    rw [List.find?_cons_of_neg (by simpa using Ne.symm hj)]
    rfl
  refine (At2.call (B := B) (P' := fun g' d ↦ PAft c g0 bl M g' d ∧ ((g' z).setWidth 32 = 0 ↔ s1 = s2))
    (H' := fun g a ↦ heap c g a ∨ D a) hA hm hpc hbcmp.keeps ⟨hPc, (by call_rule hL.df)⟩ rfl
    (σ := []) (res := [(.rax, z)]) (resM := []) (p := q) (lim := lim0) (clim := []) (cp := [])
    (Rc := scratch st1.data c.S) hok fun st2 ⟨⟨hiff, hso, hsaved⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦
      ⟨_, hgo st2.data, h.p.2, { h with p := h.p.1 }⟩
  · refine ⟨⟨fun a ha ↦ hso a fun h ↦ ha (.inr (.inl h)), fun a h ↦ .inl (he.ok.scratch_out hrsp1 h),
        fun r b n hr i hi h ↦ ?_, hsaved.2.toRel, hsaved.1⟩, (fun x hx ↦ by cases hx),
      fresh2_none (by rw [hrsB, List.length_append]; exact hq), hal _ _ (hgo st2.data), fun a ha ↦ ?_, fun a h ↦ ?_, ?_⟩
    · by_cases h12 : r < 12
      · exact (rs2_base_clean he hl hrsA hlb hA h12 hr).2.2 i hi (he.ok.scratch_out hrsp1 h)
      · rcases hwin r b n (by omega) hr i hi with h' | h'
        · exact he.ok.not_scratchRet_of_heapish h' (he.ok.scratch_sub hrsp1 (scratchRet_of_scratch' h))
        · exact held_scratch he hrt1 hrsp1 h' h
    · exact frameAl_carry (A := A) (B := B) (g := g) (d := st.data) hrsA hrsB (hgo _ 17 (by omega))
        (hgo _ 156 (Ne.symm hz')) (fun a ha ↦ hA.m.bounds a.1 a.2 (show a ∈ A.bounds by rw [hbA]; exact ha)) a
        (by rw [hbB] at ha; exact ha)
    · rw [List.append_nil] at h
      exact (frame_covD (A := A) (B := B) hrs hrs' hdA hdB (hgo _ 17 (by omega)) a h).elim .inl fun h ↦ .inr (.inl h)
    · refine ⟨
        { df := hdf2.trans hL.df
          ghosts := fun j hj ↦ (hgo _ j (by omega)).trans (hP.ghosts j hj)
          rt := ⟨σ', hrt1.keep hso hsaved.2 (fun a h ↦ he.ok.safe_scratch hrt1.own hrsp1 (scratchRet_of_scratch' h))
            fun a h ↦ he.ok.mapped_scratchRet hkm (he.ok.scratch_sub hrsp1 (scratchRet_of_scratch' h))⟩
          mem := hM _ _ (fun a ha ↦ hso a (held_scratch he hrt1 hrsp1 ha)) hL.mem }, ?_⟩
      rw [hgz]
      show (reg st2.data .rax).setWidth 32 = 0 ↔ _
      rw [hiff, hdi, hsi, hdx, hbs hb1, hlen, hbs hb2]
      exact ⟨utf8_inj, fun h ↦ h ▸ rfl⟩

variable {X : Region} {o : Nat} {e p ctrl : BitVec 64} {s : String} {v n m b : Nat}
  {t : HashTable.RawTable String Nat} {tm : String → Option Nat}

/-- **543's call**: the bucket's key, as long as the name, compared with it, to 551: ghost 129's low half is zero
exactly when it is the name. -/
theorem c543_call (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpecDf c.S) (H : NmH c bl M X o e p s)
    (hT : TabIn bl M ctrl t tm) (hE : TabEnt M ctrl t) (hL : Left t s n m) (hG : BktG g1 e p s v ctrl t n m b g)
    (hA : AtD k c D c543 (PAft c g0 bl M) g st) {st1 : MachineState}
    (hm : Match (c543.envAt k g st.data) wk543.S3 st1.data)
    (hpc : Stop.Ok (c543.envAt k g st.data) k st1 (.call "bcmp" 551))
    (hc : (SBool.not (.cmp .eq .W64 (.load 13 8 8) (.var 94))).eval (c543.envAt k g st.data) = false) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, j ≠ 129 → g' j = g j) ∧
      ((g' 129).setWidth 32 = 0 ↔ t.key (grpI t s n b) = s) ∧ AtD k c D c551 (PAft c g0 bl M) g' st') st1 := by
  have hP : PAft c g0 bl M g st.data := hA.p
  have hM := H.held
  obtain ⟨-, -, -, hok⟩ := ok_c543F
  obtain ⟨r0, r1, r2, r3, -⟩ := call_c543_3
  have hrs : c543.rs = baseRs ++ [(52, 32), (156, 16), (124, 16), (128, 24)] := rfl
  have hfull := hL.full hT.rep hG.bit
  obtain ⟨q, hqw, hq⟩ := hE (grpI t s n b) Nat.and_le_right hfull
  obtain ⟨σ', hrt⟩ := hP.rt
  -- the windows' bases
  have e13 : (c543.envAt k g st.data).regions[13]? = some (g 128, 24) := rfl
  have b12 : (c543.envAt k g st.data).base 12 = g 124 :=
    Env.base_eq (show (c543.envAt k g st.data).regions[12]? = some (g 124, 16) from rfl)
  have b13 : (c543.envAt k g st.data).base 13 = g 128 := Env.base_eq e13
  -- the key's entry
  obtain ⟨w0, w8, -, -⟩ := hq _ hP.mem
  have l0 : (c543.envAt k g st.data).load 13 0 8 = q := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, b13, hG.bkt, BitVec.add_zero]
    refine (congrArg (BitVec.ofNat 64) w0.2).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l8 : (c543.envAt k g st.data).load 13 8 8 = BitVec.ofNat 64 (t.key (grpI t s n b)).utf8ByteSize := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, b13, hG.bkt]
    exact congrArg (BitVec.ofNat 64) w8.2
  have hks : (t.key (grpI t s n b)).utf8ByteSize < 2 ^ 64 := by
    have := ProverAsm.Runtime.wordOf_lt_pow st.data.dmem
      (HashTable.bucketAt ctrl 24 (grpI t s n b) + BitVec.ofNat 64 8) 8
    rw [w8.2] at this
    simpa using this
  have hsz : s.utf8ByteSize < 2 ^ 64 := Nat.lt_trans H.lt (by decide)
  have hlen : (t.key (grpI t s n b)).utf8ByteSize = s.utf8ByteSize := by
    have h1 : ((c543.envAt k g st.data).load 13 8 8 == g 94) = true := by
      have h2 : (!(low .W64 ((c543.envAt k g st.data).load 13 8 8) == low .W64 (g 94))) = false := hc
      rwa [low_W64, low_W64, Bool.not_eq_false'] at h2
    rw [beq_iff_eq, l8, hG.mt.pr.gh.len] at h1
    exact ofNat_eq hks hsz h1
  -- the arguments, and the strings at the call
  have hmem1 : M st1.data.dmem := (hP.leaf (g' := g) he hrs hA hM hm (callOk2_within hok) fun _ _ ↦ rfl).mem
  have hdi : reg st1.data .rdi = q := (hm.regs .rdi _ r1).trans l0
  have hsi : reg st1.data .rsi = p := (hm.regs .rsi _ r2).trans hG.mt.pr.gh.ptr
  have hdx : (reg st1.data .rdx).toNat = (t.key (grpI t s n b)).utf8ByteSize := by
    rw [show reg st1.data .rdx = g 94 from hm.regs .rdx _ r3, hG.mt.pr.gh.len, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsz, hlen]
  have hwp : NoWrap p s.utf8ByteSize := by
    by_cases h0 : 0 < s.utf8ByteSize
    · exact (H.area h0).2.1
    · unfold NoWrap
      have := p.isLt
      omega
  -- the aliases, on the ghosts
  have a1 : g 62 + g 126 = g 124 := by
    have h := hA.m.aliases (.bin .add .W64 (.var 62) (.var 126)) 12 0 (by decide +kernel)
    have h' : BinOp.apply .add .W64 (g 62) (g 126) = g 124 :=
      h.trans ((congrArg (· + BitVec.ofInt 64 0) b12).trans (BitVec.add_zero _))
    simpa only [BinOp.apply, low_W64, ext_W64] using h'
  have a2 : g 62 + g 127 * 8#64 = g 128 + 24#64 := by
    have h := hA.m.aliases bktE 13 24 (by decide +kernel)
    have h' : BinOp.apply .add .W64 (g 62) (BinOp.apply .mul .W64 (g 127) (BitVec.ofNat 64 8)) = g 128 + 24#64 :=
      h.trans (congrArg (· + BitVec.ofInt 64 24) b13)
    simpa only [BinOp.apply, low_W64, ext_W64] using h'
  refine bcmp_ret he hl hbcmp (A := c543) (B := c551) (mA := [(124, 16), (128, 24)]) rfl rfl rfl rfl rfl rfl rfl
    (z := 129) (q := 14) (by decide) (by decide) (by decide) hok (fun g' d hg a ha ↦ ?_) (fun r b2 n2 h12 hr ↦ ?_) hM hA
    hP r0 hm hpc hdi hsi hdx hlen hqw hwp (hq _ hmem1).2.2.2 (H.ref _ hmem1).2.2
  · have a1' : g' 62 + g' 126 = g' 124 := by
      rw [hg 62 (by decide), hg 126 (by decide), hg 124 (by decide)]
      exact a1
    have a2' : g' 62 + g' 127 * 8#64 = g' 128 + 24#64 := by
      rw [hg 62 (by decide), hg 127 (by decide), hg 128 (by decide)]
      exact a2
    simp only [c551, both, bktE, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · refine Eq.trans ?_ (BitVec.add_zero _).symm
      show BinOp.apply .add .W64 (g' 62) (g' 126) = g' 124
      simp only [BinOp.apply, low_W64, ext_W64]
      exact a1'
    · refine Eq.trans ?_ (BitVec.add_zero _).symm
      show BinOp.apply .add .W64 (g' 126) (g' 62) = g' 124
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_comm _ _).trans a1'
    · show BinOp.apply .add .W64 (g' 62) (BinOp.apply .mul .W64 (g' 127) (BitVec.ofNat 64 8)) = g' 128 + 24#64
      simp only [BinOp.apply, low_W64, ext_W64]
      exact a2'
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 127) (BitVec.ofNat 64 8)) (g' 62) = g' 128 + 24#64
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_comm _ _).trans a2'
  · have hlt : r < 14 := by
      by_contra hc
      have hr' : (c543.regions g)[r]? = some (b2, n2) := hr
      rw [Cut.regions_get, List.getElem?_eq_none (show c543.rs.length ≤ r by show 14 ≤ r; omega)] at hr'
      cases hr'
    rcases (by omega : r = 12 ∨ r = 13) with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
        ((show (c543.envAt k g st.data).regions[12]? = some (g 124, 16) from rfl).symm.trans hr))
      rw [hG.mt.base]
      exact fun i hi ↦ .inl ((group_win hrt hT (probeAt_le t (strFoldHash s) n)).2.2 i hi)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e13.symm.trans hr))
      rw [hG.bkt]
      exact fun i hi ↦ .inl ((bucket_win hrt hT (i := grpI t s n b) Nat.and_le_right).2.2 i hi)

#guard_axioms bcmp_ret
#guard_axioms c543_call

end

end ProverX64V3Clmul.Execute.ExecOnce
