module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Topology.RandomKeys
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PerfCores.State
public import ProverAsm.Runtime.X64.Topology.Str.Contract
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `perf_cores`: the calls of the status and of the hash keys

`perf_cores` compares a line of the process status with a key (`Cr.bcmp`), trims what follows the key (`Cr.trim`),
takes the thread's block of thread-local storage (`Cr.tls`), and draws the keys of its hash set if the thread has none
(`Cr.hrk`). The last writes statics that must stay valid for the next caller, so its return is `Cr.callR`, which takes
that from the callee. `Ent.hrk_word`, `Cr.random`: what `hashmap_random_keys` needs holds at its call.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

@[expose] public section

/-- **The blocks `L` are as they were.** -/
def Same (L : List Blk) (m m' : MachineData) : Prop :=
  ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q

/-- **The hash keys may be drawn**: the thread had none at the entry. -/
def NoKeys [Kraken.Labels] (tb : BitVec 64) (m0 : MachineData) : Prop := ¬ WordAt m0.dmem (hashKeysCell tb + 16#64) 1 1

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L L' tk gv : List Blk}
  {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)} {G : BitVec 64 → Prop}

/-- **A call's return**, for a callee that may write the statics of `hashmap_random_keys` and leaves them valid. -/
theorem Cr.callR (h : Cr rt S σ0 tb R m0 0 σ L ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → WrC S tb m0 p ∨ InBlks L p) (hrd : RandomStatics m2.dmem) (hsub : ∀ q ∈ ex', q ∈ ex)
    (hks : keptOk ex' = true) (hGf : ∀ o ∈ kept ex', ∀ i < 8, ¬ G (HashSet.fr fsz m0 + BitVec.ofNat 64 (o + i))) :
    Cr rt S σ0 tb R m0 8 σ' (gv ++ L') ex' m2 := by
  have hF : fsz ≤ S := by omega
  have htk : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  refine ⟨h.body.call e hL fun p hp ↦ hp.elim (hG p) fun h' ↦ .inl (.inl ?_),
    ⟨by rw [hr, h.rsp0], fun q hq ↦ ?_, fun r hr ↦ (nomatch hr), e.df⟩, fun _ ↦ hrd⟩
  · have h1 := he.stk.1
    rw [scratch_iff (by rw [h.rsp0, fr_toNat he.stk hF]; omega), h.rsp0, fr_toNat he.stk hF] at h'
    rw [scratch_iff h1]
    omega
  · have hq0 : q ∈ ex ++ svOf fsz m0 pu := by
      rw [List.mem_append] at hq ⊢
      exact hq.imp (hsub q) id
    have hq1 : q.1 ∈ kept ex' := by
      simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
      simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
      rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
      · exact .inl (.inl ⟨q, hq, rfl⟩)
      · exact .inl (.inr ⟨x, hx, rfl⟩)
      · exact .inr rfl
    have h2 := List.all_eq_true.mp hks _ hq1
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
    refine (h.fr.saved q hq0).of_agree fun i hi ↦ e.post.2.2.2.1 _ ?_
    rw [addr_add]
    exact call_avoid h.body he.pre no_blk h.rsp0 hS htk (by omega) (by omega) (hGf _ hq1 i hi)

/-! ## The keys' statics -/

/-- What `hashmap_random_keys` reads or writes is data memory at the entry. -/
theorem Ent.hrk_mapped (he : Ent rt S σ0 tb m0) {r : Blk} (hr : r ∈ hrkRegions) : Mapped m0.dmem r.1 r.2 := by
  obtain ⟨-, cl, -, gt, -, -, -, -, -, op, j1, j2, mc, mo, -⟩ := he.random
  have tab : ∀ {l : Label} {f : Nat → Label}, JumpAt m0.dmem l f → Mapped m0.dmem (Kraken.label! l).toBitVec 152 :=
    fun {l f} h i hi ↦ by
      obtain ⟨v, hv, -⟩ := h (i / 4) (by omega)
      have h1 := hv.1 (i % 4) (by omega)
      rwa [addr_add, show 4 * (i / 4) + i % 4 = i by omega] at h1
  rcases List.mem_append.mp hr with h | h
  · exact (he.keys.2.2.2.2.1 r h).1
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact cl.1
      · exact mo
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hl with hl | hl
      · exact (gt.1 l hl).1
      · obtain rfl := List.mem_singleton.mp hl
        rcases gt.2 with h | h
        · exact h.1
        · exact h.1
  · simp only [hrkImageReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact op.1
    · exact tab j1
    · exact tab j2
    · exact mc

/-- They are no memory of the runtime's or of the function's blocks. -/
theorem Ent.hrk_zone (he : Ent rt S σ0 tb m0) {r : Blk} (hr : r ∈ hrkRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ Zone σ0 [] m0 p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  exact fun h ↦ h.elim ((he.random.2.2.2.2.2.2.1 r hr).2 i hi).2
    fun h ↦ h.elim (not_isNone_of_isSome (he.hrk_mapped hr i hi)) not_inBlks_nil

/-- **A word that `hashmap_random_keys` reads** is there throughout. -/
theorem Ent.hrk_word (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrC S tb m0) R m0 σ L m) {r : Blk}
    (hr : r ∈ hrkReads) {o n v : Nat} (ho : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  have hrr : r ∈ hrkRegions := List.mem_append_right _ hr
  have hin : ∀ i < n, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact inRange_at (he.random.2.2.2.2.2.2.1 r hrr).1 (by omega)
  exact hB.word hw (fun i hi ↦ (he.hrk_still hr (he.hrk_mapped hrr) (hin i hi)).1)
    fun i hi ↦ (he.hrk_still hr (he.hrk_mapped hrr) (hin i hi)).2

/-- **What `hashmap_random_keys` needs** holds at a call of the function's. -/
theorem Cr.random (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    HrkStatics S' σ m ∧ RandomInit S' σ m := by
  have hB := h.body
  have hns : ∀ p, scratchRet m S' p → scratchRet m0 S p := fun p hp ↦
    scratchRet_down he.stk h.rsp0 hS hp
  have hreg : ∀ r ∈ hrkRegions, ∀ i < r.2, ¬ scratchRet m S' (r.1 + BitVec.ofNat 64 i) ∧
      ¬ σ.own (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ by
    have h1 := he.random.2.2.2.2.2.2.1 r hr
    exact ⟨fun hs ↦ (h1.2 i hi).1 (hns _ hs), fun ho ↦ he.hrk_zone hr (inRange_at h1.1 hi) (hB.own _ ho)⟩
  have hmap : ∀ r ∈ hrkRegions, Mapped m.dmem r.1 r.2 := fun r hr i hi ↦ hB.kept _ (he.hrk_zone hr (inRange_at (he.random.2.2.2.2.2.2.1 r hr).1 hi)) (he.hrk_mapped hr i hi)
  obtain ⟨st, cl, os, gt, pw, ap, ns, -, ga, op, j1, j2, -, -, pe⟩ := he.random
  have hz : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have w0 : ∀ {a : BitVec 64} {v : Nat}, (a, 8) ∈ hrkReads → WordAt m0.dmem a 8 v → WordAt m.dmem a 8 v :=
    fun {a v} hr hw ↦ by
      have h1 := he.hrk_word hB hr (o := 0) (n := 8) (v := v) (Nat.le_refl 8) (by rw [hz]; exact hw)
      rwa [hz] at h1
  have im : ∀ {r : Blk}, r ∈ hrkImageReads → r ∈ hrkReads := fun h ↦ List.mem_append_right _ h
  have tab : ∀ {l : Label} {f : Nat → Label}, ((Kraken.label! l).toBitVec, 152) ∈ hrkReads → JumpAt m0.dmem l f →
      JumpAt m.dmem l f := fun {l f} hr hj i hi ↦ by
    obtain ⟨v, hv, h2⟩ := hj i hi
    exact ⟨v, he.hrk_word hB hr (show 4 * i + 4 ≤ 152 by omega) hv, h2⟩
  have m1 : ((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8) ∈ hrkReads :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have m2 : ((Kraken.label! hrkOsTable).toBitVec, 24) ∈ hrkReads :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have slot : ∀ {l : Label}, l ∈ hrkLibcSyms ++ ["getrandom"] → (gotAddr l, 8) ∈ hrkReads := fun h ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
  have mg := slot (List.mem_append_right _ (List.mem_singleton_self "getrandom"))
  have m3 : ((Kraken.label! ".LCPI1124_0").toBitVec, 16) ∈ hrkReads := im (by simp [hrkImageReads])
  refine ⟨fun r hr ↦ ?_, h.rnd st, w0 m1 cl, he.hrk_word hB m2 (o := 16) (n := 8) (show 16 + 8 ≤ 24 by decide) os,
    ⟨fun l hl ↦ w0 (slot (List.mem_append_left _ hl)) (gt.1 l hl), Or.imp (w0 mg) (w0 mg) gt.2⟩, pw, ap,
    fun r hr ↦ ⟨(ns r hr).1, hreg r hr⟩, (h.callPre he hS).2.2, ga, w0 (im List.mem_cons_self) op,
    tab (im (by simp [hrkImageReads])) j1, tab (im (by simp [hrkImageReads])) j2,
    hmap _ (List.mem_append_right _ m3), hmap _ (List.mem_append_right _ m2), pe⟩
  have hrr : r ∈ hrkRegions := List.mem_append_left _ hr
  exact ⟨hmap r hrr, (ns r hrr).1, hreg r hrr⟩

/-- **A constant of the image** at a callee's entry. -/
theorem Cr.imgOk (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {r : Blk}
    (hr : r ∈ topoImageReads) : CallerBytes σ S' m r.1 r.2 := by
  obtain ⟨h1, h2, h3⟩ := he.img.1 r hr
  exact h.body.callerBytes he.pre h.rsp0 hS
    ⟨h1, h2, fun i hi ↦ let h4 := h3 _ (inRange_at h2 hi); ⟨h4.2.1, h4.1⟩⟩ fun _ _ ↦ not_inBlks_nil

/-- **A part of a block** at a callee's entry. -/
theorem Cr.partOk (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {a : BitVec 64}
    {n o c : Nat} (hb : (a, n) ∈ L) (ho : o + c ≤ n) : CallerBytes σ S' m (a + BitVec.ofNat 64 o) c := by
  obtain ⟨h1, h2, h3⟩ := h.body.blk he.pre no_blk h.rsp0 hS hb
  have hlt := h.blk_lt hb
  have h4 : Rd m.dmem (a + BitVec.ofNat 64 o) c := Rd.sub ⟨h1, h2⟩ ho (by omega)
  refine ⟨h4.1, h4.2, fun i hi ↦ ?_⟩
  rw [addr_add]
  exact h3 (o + i) (by omega)

end

section
variable [Host] {rt : Runtime} {S S' k j : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 : MachineData} {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- **`bcmp(a, b, n)`**: RAX's low half is `0` exactly if the bytes are the same. -/
theorem Cr.bcmp (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (hb : BcmpSpecDf S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "bcmp" ∧ retOf st.data = Host.addrOf (k + j)) {a b : BitVec 64}
    {n : Nat} (hdi : reg st.data .rdi = a) (hsi : reg st.data .rsi = b) (hdx : (reg st.data .rdx).toNat = n)
    (ha : Rd st.data.dmem a n) (hb' : Rd st.data.dmem b n) (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S k σ0 tb R m0 ex j L st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Same L st.data st'.data ∧
      ((reg st'.data .rax).setWidth 32 = 0 ↔ NativeRustcX64.bytesOf st.data.dmem a n =
        NativeRustcX64.bytesOf st.data.dmem b n)) st := by
  have hpre := h.callPre he hS
  refine ((hb.call_keeps hpc.1 (by
    unfold BcmpPre
    simp only [hdi, hsi, hdx]
    exact ⟨hpre.1.1, ha.1, hb'.1, ha.2, hb'.2⟩) (by call_rule h.fr.df))).mono fun st' ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ ↦ ?_
  simp only [hdi, hsi, hdx] at h3
  have e := eff_scratch hpre ⟨h4, h5⟩ (h6.trans h.fr.df)
  exact ⟨⟨h1.trans hpc.2, σ, h.call he hS e h2 (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) hks fun _ _ _ _ h ↦ h⟩,
    h5.1, fun b hb q hq ↦ h.call_keeps he hS e (.refl _) hb hq id, h3⟩

/-- **`trim_matches`** of a text in one of the function's blocks: a part of it. -/
theorem Cr.trim (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (ht : TrimSpec trimParallelLabel rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hpc : st.pc = Kraken.label! trimParallelLabel ∧ retOf st.data = Host.addrOf (k + j)) {a : BitVec 64}
    {n o c : Nat} (hb : (a, n) ∈ L) (ho : o + c ≤ n) (hdi : reg st.data .rdi = a + BitVec.ofNat 64 o)
    (hsi : (reg st.data .rsi).toNat = c) (htx : StrAt st.data.dmem (a + BitVec.ofNat 64 o) c)
    (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ (Back rt S k σ0 tb R m0 ex j L st' ∧
      ∃ i, reg st'.data .rax = a + BitVec.ofNat 64 (o + i) ∧ i + (reg st'.data .rdx).toNat ≤ c) ∨ TopoOut st') st := by
  have hw : ((Kraken.label! whiteMap).toBitVec, 256) ∈ topoImageReads := by
    refine List.mem_append_right _ (List.mem_map.mpr ⟨(whiteMap, 256), List.mem_append_right _ ?_, rfl⟩)
    simp [topoImageCallees, whiteMap]
  refine (stop_apply (ht σ) hpc.1 ⟨h.callOk (tk := []) (L' := L) he hS (.refl _), ?_, ?_, h.imgOk he hS hw,
    Nat.mod_one _⟩).mono fun st' h1 ↦ h1.imp (fun ⟨h1, h2, e, _, ⟨i, h3, h4⟩, _⟩ ↦ ?_) .stop
  · rw [hdi, hsi]
    exact h.partOk he hS hb ho
  · rw [hdi, hsi]
    exact htx
  · rw [hdi, addr_add] at h3
    rw [hsi] at h4
    exact ⟨⟨h1.trans hpc.2, σ, h.call he hS e h2 (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) hks fun _ _ _ _ h ↦ h⟩,
      i, h3, h4⟩

/-- **`__tls_get_addr`** for `KEYS`: the thread's block. -/
theorem Cr.tls (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (ht : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hpc : st.pc = Kraken.label! "__tls_get_addr@PLT" ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = (Kraken.label! keysTlsIndexLabel).toBitVec) (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S k σ0 tb R m0 ex j L st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Same L st.data st'.data ∧
      reg st'.data .rax = tb) st := by
  have hr : ((Kraken.label! keysTlsIndexLabel).toBitVec, 16) ∈ topoImageReads :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hi := h.imgOk he hS hr
  have hw : WordAt st.data.dmem ((Kraken.label! keysTlsIndexLabel).toBitVec + 8#64) 8 0 :=
    he.img_word h.body hr (o := 8) (n := 8) (show 8 + 8 ≤ 16 by decide) he.img.2.2.2.1
  refine (Spec.apply (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt ht hplt σ) hpc.1
    ⟨(h.callPre he hS).1, by rw [hdi]; exact hi.1, by rw [hdi]; exact hi.2.1, (by call_rule h.fr.df)⟩).mono
    fun st' ⟨h1, h2, ⟨σ', h3, h4, h5, h6⟩, h7⟩ ↦ ?_
  have e : Eff rt S' σ σ' NoG [] [] st.data st'.data := ⟨rtPost_mono h3 (fun _ h ↦ h.elim) fun _ h ↦ h.elim,
    fun p hp ↦ (h3.2.2.2.2.1 p hp).imp id fun h ↦ h.imp id fun h ↦ h.elim, fun R hR ↦ ⟨[], by rw [h4]; exact hR⟩,
    fun _ hb ↦ (nomatch hb), h6, h7, fun _ h ↦ .inl (h4 ▸ h)⟩
  refine ⟨⟨h1.trans hpc.2, σ', h.call he hS e h2 (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) hks fun _ _ _ _ h ↦ h⟩,
    e.post.1.1, fun b hb q hq ↦ h.call_keeps he hS e (.refl _) hb hq id, ?_⟩
  rw [h5, hdi, hw.2]
  exact BitVec.add_zero tb

/-- **`hashmap_random_keys`**: two words in RAX and RDX. -/
theorem Cr.hrk (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (hh : RandomKeysSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S)
    (hpc : st.pc = Kraken.label! hashmapRandomKeysLabel ∧ retOf st.data = Host.addrOf (k + j)) (hnk : NoKeys tb m0)
    (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ (Back rt S k σ0 tb R m0 ex j L st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Same L st.data st'.data) ∨ TopoOut st') st := by
  have hF : fsz ≤ S := by omega
  obtain ⟨g1, g2⟩ := h.random he hS
  refine (TopoOrOut.call (hh σ) hpc.1 ⟨(h.callPre he hS).1, h.fr.df, g1, g2⟩).mono
    fun st' h1 ↦ h1.imp (fun ⟨h1, h2, ⟨σ1, h3, h4, h5, h6, h7⟩, h8⟩ ↦ ?_) id
  obtain ⟨σ', e⟩ := OncePost.eff (rt := rt) (S' := S') (σ := σ) (m := st.data) (m1 := st'.data)
    ⟨⟨σ1, h3, h4, h5, h6⟩, h8⟩
  have hreg : ∀ r ∈ hrkWrites, r ∈ hrkRegions := fun r hr ↦ List.mem_append_left _ hr
  refine ⟨⟨h1.trans hpc.2, σ', h.callR he hS e h2 (.refl _) (fun p hp ↦ .inl (.inr (.inr (.inr (.inr ⟨hnk, .inr hp⟩)))))
    h7 (fun _ h ↦ h) hks fun o ho i hi ⟨r, hr, hp⟩ ↦ ?_⟩, e.post.1.1,
    fun b hb q hq ↦ h.call_keeps he hS e (.refl _) hb hq fun ⟨r, hr, hp⟩ ↦
      he.hrk_zone (hreg r hr) hp (h.body.zone q ⟨b, hb, hq⟩)⟩
  have h9 := List.all_eq_true.mp hks o ho
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h9
  obtain ⟨x, hx, hx'⟩ := inRange_off hp
  have hs : scratchRet m0 S (HashSet.fr fsz m0 + BitVec.ofNat 64 (o + i)) := frame_scr he.stk hF (by omega)
  rw [hx'] at hs
  exact ((he.random.2.2.2.2.2.2.1 r (hreg r hr)).2 x hx).1 hs

end

end

end ProverAsm.Runtime.Topo.PerfCores
