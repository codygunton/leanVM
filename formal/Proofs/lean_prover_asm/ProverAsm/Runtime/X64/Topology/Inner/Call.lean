module

public import ProverX64V3Clmul.Shim.StartK.FromUtf8
public import ProverAsm.Runtime.X64.Topology.Inner.Kit
public import ProverAsm.Runtime.X64.Topology.Str.Utf8
public import ProverAsm.Runtime.X64.Topology.PathBack.PopContract
public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverAsm.Runtime.Mono

/-!
# The calls that the two callers of the file functions share

- `St.selfEff`: a call that writes the function's own blocks or a piece `G` of its memory, as an `Eff`.
- `St.cpyB`, `St.cpyF`: `memcpy` into one of the function's blocks, or into its frame.
- `St.imgC`, `St.utf8Table`: the image's constants at a callee's entry.
- `St.utf8`: `from_utf8`, whose zero tag says that the bytes are a string (`StrAt`).
-/

namespace ProverAsm.Runtime.Topo.Inner

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Shim (utf8WidthLabel utf8WidthBytes)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' F : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64}
  {take R L : List Blk} {gs : List (BitVec 64)} {m0 m m1 m2 : MachineData} {ex : List (Nat × BitVec 64)}
  {ws : List (Nat × Nat × BitVec 64)} {G : BitVec 64 → Prop}

/-- **A call that writes the blocks `L` of its caller, and `G`**, and nothing of the runtime's. -/
theorem selfEff (h : CallOk rt S' σ L m) (hG : ∀ p, G p → (m.dmem.get? p).isSome ∧ ¬ Zone σ L m p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) (hsv : Saved m m1)
    (hs : SameOutside m.dmem m1.dmem fun p ↦ scratch m S' p ∨ G p ∨ InBlks L p) (hd : m1.df = false) :
    Eff rt S' σ σ G L L m m1 := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨R', hR⟩, h4⟩ := h
  have hsc : ∀ p, scratch m S' p → scratchRet m S' p := fun p hp ↦ by
    have h5 := h1.1.1
    rw [scratch_iff h5] at hp
    rw [scratchRet_iff h5 h1.1.2.1]
    omega
  have hW : WrOk σ L m fun p ↦ scratch m S' p ∨ G p := ⟨fun p hp ↦ hp.elim
    (fun hp ↦ ⟨stackOk_mapped h1.1 (hsc p hp), zone_off_stack h1 h4 (hsc p hp)⟩) (hG p),
    fun l hl i hi hp ↦ hp.elim (fun hp ↦ h1.2.2.2.2.2 l hl i hi (hsc _ hp)) (hg l hl i hi)⟩
  exact ((Body.start h1 hR).write hW hsv.2 hs fun p hp ↦ hp.elim (fun h ↦ .inl (.inl h)) fun hp ↦
    hp.elim (fun h ↦ .inl (.inr h)) .inr).eff hR (.refl _) (fun _ h ↦ h) hsv.1 hd

/-- **A constant of the image** at a callee's entry. -/
theorem St.namedC (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (hr : ∀ i < n, Named tb (a + BitVec.ofNat 64 i)) :
    CallerBytes σ S' m a n := ⟨fun i hi ↦ h.body.kept _ (c.named_zone (hr i hi)) (c.keys.named (hr i hi)).1, hn, fun i hi ↦
  ⟨fun ho ↦ c.named_zone (hr i hi) (h.body.own _ ho), fun hs ↦ (c.keys.named (hr i hi)).2.1
    (scratchRet_down c.stk h.rsp0 hS hs)⟩⟩

theorem St.imgC (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0) (hS : F + S' ≤ S)
    {r : Blk} (hr : r ∈ topoImageReads) : CallerBytes σ S' m r.1 r.2 :=
  let ⟨h1, h2⟩ := c.img_named (.inl hr)
  h.namedC c hS h1 h2

/-- A byte of the image is there throughout. -/
theorem Ctx.img_get (c : Ctx rt S F σ0 tb take R gs m0) (hB : Body rt σ0 take (Wr S gs m0) R m0 σ L m) {r : Blk}
    (hr : r ∈ topoImageReads) {i : Nat} (hi : i < r.2) :
    m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := c.img_named (.inl hr)
  have hn := h2 i hi
  refine hB.get_eq (c.named_zone hn) fun hp ↦ ?_
  rcases c.wr_named hp with h | h | h
  · exact (c.keys.named hn).2.1 (c.scr h)
  · exact h hn
  · exact c.keys.read_static (.inl ⟨r, hr, Hrk.inRange_at h1 hi⟩) (IoG.statics h)

/-- **The table of the widths of UTF-8 sequences** at a callee's entry. -/
theorem St.utf8Table (h : St rt S F σ0 take R gs m0 0 σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0)
    (hS : F + S' ≤ S) : PathBack.Utf8Table S' m := by
  have hr : ((Kraken.label! utf8WidthLabel).toBitVec, 256) ∈ topoImageReads :=
    topoReads_lab (l := utf8WidthLabel) (n := 256) (by decide +kernel)
  obtain ⟨h1, h2, h3⟩ := h.imgC c hS hr
  have hl : utf8WidthBytes.length = 256 := by decide +kernel
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (c.img_get h.body hr (i := i) (hl ▸ hi)).trans (c.keys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi)
  · rw [show ProverAsm.Statement.tableAlign utf8WidthLabel = 1 by decide +kernel]
    exact Nat.mod_one _
  · show Mapped _ _ utf8WidthBytes.length
    rw [hl]
    exact h1
  · show NoWrap _ utf8WidthBytes.length
    rw [hl]
    exact h2
  · show Apart _ utf8WidthBytes.length (rspOf m - BitVec.ofNat 64 S') (S' + 8)
    rw [hl]
    have h4 := (h.body.rtPre c.pre c.ok.2.2 h.rsp0 hS).1
    have h5 := h4.1
    have h6 := h4.2.1
    refine apart_of_off (by decide) (by omega) h2 ?_ fun i hi ↦ (h3 i hi).2
    unfold NoWrap
    rw [toNat_sub_of_le h5]
    omega

end

section
variable [Host] {rt : Runtime} {S S' F k j : Nat} {σ0 σ : RtState} {tb : BitVec 64} {take R L : List Blk}
  {gs : List (BitVec 64)} {m0 m : MachineData} {ex : List (Nat × BitVec 64)} {ws : List (Nat × Nat × BitVec 64)}
  {st : MachineState} {s a : BitVec 64} {n len : Nat}

omit [Host] in
/-- `memcpy`'s bytes, off the call's stack. -/
theorem cpy_bytes {m' : MachineData} (h : UpToScratch S' MemcpyPost m m')
    (hoff : ∀ p, InRange (reg m .rdi) (reg m .rdx).toNat p → ¬ scratch m S' p)
    (hn : NoWrap (reg m .rdi) (reg m .rdx).toNat) :
    BytesAt m'.dmem (reg m .rdi) (NativeRustcX64.bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) := by
  obtain ⟨⟨d, hq, hs⟩, -⟩ := h
  intro i hi
  have hi' : i < (reg m .rdx).toNat := by
    simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi
  exact (hs _ (hoff _ (Hrk.inRange_at hn hi'))).trans (hq.2.1 i hi)

/-- **`memcpy` into a block** of the function's: `n` bytes from `s`, to `o` in the block of `len` bytes at `a`. -/
theorem St.cpyB (h : St rt S F σ0 take R gs m0 0 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    (hc : MemcpySpec rt S') (hS : F + S' ≤ S) (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j))
    (hb : (a, len) ∈ L) {o : Nat} (hpos : 0 < n) (hn : o + n ≤ len) (hdi : reg st.data .rdi = a + BitVec.ofNat 64 o)
    (hsi : reg st.data .rsi = s) (hdx : (reg st.data .rdx).toNat = n) (hsm : Mapped st.data.dmem s n) (hsw : NoWrap s n)
    (hso : ∀ i < n, ¬ InBlks L (s + BitVec.ofNat 64 i)) (hks : fsOk F (kept F ex) [] = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S F k σ0 take R gs m0 ex ws j L st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      BytesAt st'.data.dmem (a + BitVec.ofNat 64 o) (NativeRustcX64.bytesOf st.data.dmem s n) ∧
      ∀ p, InBlks L p → ¬ InRange (a + BitVec.ofNat 64 o) n p → st'.data.dmem.get? p = st.data.dmem.get? p) st := by
  have hok := h.callOk c hS (tk := L) (L' := []) (by rw [List.append_nil])
  have hst := hok.1.1.1
  have hdst := h.blkC c hS hb hn
  have hin : ∀ p, InRange (a + BitVec.ofNat 64 o) n p → InBlks L p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    rw [addr_add]
    exact ⟨_, hb, Hrk.inRange_at (h.body.at_.2.1.2.2 _ (h.body.mem_live hb)).2.1 (by simp only; omega)⟩
  have hsc : ∀ p, scratch st.data S' p → scratchRet st.data S' p := fun p hp ↦ by
    rw [scratch_iff hst.1] at hp
    rw [scratchRet_iff hst.1 hst.2.1]
    omega
  refine (Spec.apply hc hpc.1 ⟨⟨StackOk.down hst (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hst, .of_rt (.of hok.1.2.2 h.frm.df) hok.1.1 fun q hq ↦ by
    rw [hdi, hdx] at hq
    obtain ⟨b, hb', hq'⟩ := hin q hq
    obtain ⟨i, hi, rfl⟩ := inRange_off hq'
    exact hok.1.1.2.2.1.1 b (h.body.mem_live hb') i hi⟩).mono
    fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  · rw [hdi, hdx]; exact hdst.1
  · rw [hsi, hdx]; exact hsm
  · rw [hdi, hdx]; exact hdst.2.1
  · rw [hsi, hdx]; exact hsw
  · rw [hdi, hsi, hdx]
    exact (apart_of_off hpos hpos hsw hdst.2.1 fun i hi hq ↦ hso i hi (hin _ hq)).symm
  · rw [hdi, hdx]
    have hr := hst.2.1
    refine (apart_of_off (by decide) hpos hr hdst.2.1 fun i hi hq ↦ ?_).symm
    refine hok.2.2 _ (hin _ hq) ?_
    have h5 := hst.1
    rw [scratchRet_iff h5 hr, toNat_add_of_lt (by omega)]
    omega
  have hbs := cpy_bytes h3 (fun p hp hq ↦ hok.2.2 p (hin p (by rwa [hdi, hdx] at hp)) (hsc p hq))
    (by rw [hdi, hdx]; exact hdst.2.1)
  obtain ⟨hsv, hs⟩ := memcpy_same h3
  rw [hdi, hdx] at hs
  rw [hdi, hdx, hsi] at hbs
  have e := selfEff (G := NoG) hok (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) hsv
    (fun p hp ↦ hs p fun h' ↦ hp (h'.elim .inl fun h' ↦ .inr (.inr (hin p h')))) h4
  have hC := h.call c hS e h2 (L' := []) (by rw [List.append_nil]) [] [] (fun _ h ↦ h.elim) ex ws hks rfl
    (List.all_eq_true.mpr fun _ _ ↦ rfl) (fun _ h ↦ h) fun _ h ↦ h
  rw [List.append_nil] at hC
  refine ⟨⟨h1.trans hpc.2, σ, hC⟩, hsv.1, hbs, fun p hp hq ↦ hs p fun h' ↦ h'.elim (fun h' ↦ ?_) hq⟩
  exact hok.2.2 p hp (hsc p h')

/-- **`memcpy` into the frame**: `n` bytes from `s`, to `o`, in the piece of `len` bytes there. -/
theorem St.cpyF (h : St rt S F σ0 take R gs m0 0 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    (hc : MemcpySpec rt S') (hS : F + S' ≤ S) (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j))
    {o : Nat} (h8 : 8 ≤ o) (hl0 : 0 < len) (hl : o + len ≤ F) (hn : n ≤ len)
    (hdi : reg st.data .rdi = fr F m0 + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = s)
    (hdx : (reg st.data .rdx).toNat = n) (hsm : Mapped st.data.dmem s n) (hsw : NoWrap s n)
    (hso : ∀ i < n, ¬ scratchRet m0 S (s + BitVec.ofNat 64 i)) (ex' : List (Nat × BitVec 64))
    (hsub : ∀ q ∈ ex', q ∈ ex) (hf : fsOk F (kept F ex') [(o, len)] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S F k σ0 take R gs m0 ex' ws j L st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      ∀ p, InBlks L p → st'.data.dmem.get? p = st.data.dmem.get? p) st := by
  have hok := h.callOk c hS (tk := L) (L' := []) (by rw [List.append_nil])
  have hst := hok.1.1.1
  obtain ⟨⟨hdst, -⟩, hob⟩ := h.fOut c hS (o := o) (n := len) h8 hl0 (by omega)
  have hsc : ∀ p, scratch st.data S' p → scratchRet st.data S' p := fun p hp ↦ by
    rw [scratch_iff hst.1] at hp
    rw [scratchRet_iff hst.1 hst.2.1]
    omega
  have hdw := hdst.1.2.1
  have hdn : NoWrap (fr F m0 + BitVec.ofNat 64 o) n := by unfold NoWrap at hdw ⊢; omega
  have hds : ∀ i < len, scratchRet m0 S (fr F m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact frame_scr c.stk c.hF (by omega)
  refine (Spec.apply hc hpc.1 ⟨⟨StackOk.down hst (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hst, .of_rt (.of hok.1.2.2 h.frm.df) hok.1.1 fun q hq ↦ by
    rw [hdi, hdx] at hq
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact (hdst.1.2.2 i (by omega)).1⟩).mono
    fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  · rw [hdi, hdx]; exact fun i hi ↦ hdst.1.1 i (by omega)
  · rw [hsi, hdx]; exact hsm
  · rw [hdi, hdx]; exact hdn
  · rw [hsi, hdx]; exact hsw
  · rw [hdi, hsi, hdx]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · unfold Apart
      omega
    · refine apart_of_off h0 h0 hdn hsw fun i hi hq ↦ ?_
      obtain ⟨x, hx, he⟩ := inRange_off hq
      exact hso x hx (he ▸ hds i (by omega))
  · rw [hdi, hdx]
    have h5 := hst.1
    have h6 := hst.2.1
    refine .inr ?_
    have e1 := fr_off c.stk c.hF (o := o) (by omega)
    have e2 := fr_toNat c.stk c.hF
    rw [show rspOf st.data = fr F m0 from h.rsp0, e2, e1]
    omega
  obtain ⟨hsv, hs⟩ := memcpy_same h3
  rw [hdi, hdx] at hs
  have hG : ∀ p, InRange (fr F m0 + BitVec.ofNat 64 o) n p → InRange (fr F m0 + BitVec.ofNat 64 o) len p :=
    fun p hp ↦ Nat.lt_of_lt_of_le hp hn
  have hG0 : ∀ p, InRange (fr F m0 + BitVec.ofNat 64 o) len p →
      (st.data.dmem.get? p).isSome ∧ ¬ Zone σ L st.data p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    refine ⟨hdst.1.1 i hi, ?_⟩
    rintro (hz | hz | hz)
    · exact (hdst.1.2.2 i hi).1 hz
    · exact not_isNone_of_isSome (hdst.1.1 i hi) hz
    · exact hob i hi hz
  have e := selfEff (G := InRange (fr F m0 + BitVec.ofNat 64 o) len) hok hG0 (fun l hl i hi hp ↦
    hdst.2 l hl i hi hp) hsv (fun p hp ↦ hs p fun h' ↦ hp (h'.elim .inl fun h' ↦ .inr (.inl (hG p h')))) h4
  have hC := h.call c hS e h2 (L' := []) (by rw [List.append_nil]) [(o, len)] [] (fun p hp ↦
    .inl ⟨_, List.mem_singleton_self _, hp⟩) ex' ws hf (by simp [hl]) (List.all_eq_true.mpr fun _ _ ↦ rfl) hsub
    fun _ h ↦ h
  rw [List.append_nil] at hC
  refine ⟨⟨h1.trans hpc.2, σ, hC⟩, hsv.1, fun p hp ↦ hs p fun h' ↦
    h'.elim (fun h' ↦ hok.2.2 p hp (hsc p h')) fun h' ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := inRange_off h'
  exact hob i (by omega) hp

/-- **`from_utf8`** of the first `n` bytes of a buffer at `p`, its result at `o` in the frame. -/
theorem St.utf8 (h : St rt S F σ0 take R gs m0 0 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    (hu : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec S') (h24 : 24 ≤ S') (hS : F + S' ≤ S)
    (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel ∧
      retOf st.data = Host.addrOf (k + j)) {p : BitVec 64} {cap : Nat}
    (hbl : cap ≠ 0 → (p, cap) ∈ L) (hn : n ≤ cap) {o : Nat} (h8 : 8 ≤ o) (hl : o + 24 ≤ F)
    (hdi : reg st.data .rdi = fr F m0 + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = p)
    (hdx : (reg st.data .rdx).toNat = n) (ex' : List (Nat × BitVec 64)) (hsub : ∀ q ∈ ex', q ∈ ex)
    (hf : fsOk F (kept F ex') [(o, 24)] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S F k σ0 take R gs m0 ex' ws j L st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      (∀ q, InBlks L q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∃ w, WordAt st'.data.dmem (fr F m0 + BitVec.ofNat 64 o) 8 w ∧ (w = 0 → StrAt st'.data.dmem p n)) st := by
  have hok := h.callOk c hS (tk := L) (L' := []) (by rw [List.append_nil])
  have hst := hok.1.1.1
  obtain ⟨⟨hdst, -⟩, hob⟩ := h.fOut c hS (o := o) (n := 24) h8 (by decide) (by omega)
  have hsc : ∀ q, scratch st.data S' q → scratchRet st.data S' q := fun q hq ↦ by
    rw [scratch_iff hst.1] at hq
    rw [scratchRet_iff hst.1 hst.2.1]
    omega
  have hsn : NoWrap (rspOf st.data - BitVec.ofNat 64 S') (S' + 8) := by
    have h5 := hst.1
    have h6 := hst.2.1
    unfold NoWrap
    rw [toNat_sub_of_le h5]
    omega
  -- The bytes.
  have hbt : Mapped st.data.dmem p n ∧ n < 2 ^ 63 ∧ NoWrap p n ∧
      ∀ i < n, ¬ scratchRet st.data S' (p + BitVec.ofNat 64 i) ∧ InBlks L (p + BitVec.ofNat 64 i) := by
    rcases Nat.eq_zero_or_pos cap with h0 | h0
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), by decide, Nat.le_of_lt (BitVec.isLt _),
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    · have hm := hbl (by omega)
      have hl' := h.body.at_.2.1.2.2 _ (h.body.mem_live hm)
      have h1 := hl'.2.1
      have h2 := hl'.2.2.2.1
      unfold NoWrap at h1
      simp only at h1 h2
      refine ⟨fun i hi ↦ hl'.1 i (by simp only; omega), by omega, by unfold NoWrap; omega, fun i hi ↦ ?_⟩
      have hi' : InBlks L (p + BitVec.ofNat 64 i) := ⟨_, hm, Hrk.inRange_at hl'.2.1 (by simp only; omega)⟩
      exact ⟨hok.2.2 _ hi', hi'⟩
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbt
  have hlen : (NativeRustcX64.bytesOf st.data.dmem p n).length = n := by simp [NativeRustcX64.bytesOf]
  have hbytes : BytesAt st.data.dmem p (NativeRustcX64.bytesOf st.data.dmem p n) := fun i hi ↦ by
    rw [hlen] at hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hb1 i hi)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]
  refine (Spec.apply (hu (NativeRustcX64.bytesOf st.data.dmem p n)) hpc.1 ⟨h.frm.df, hst, h24, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, fun hne ↦ ?_, h.utf8Table c hS⟩).mono fun st' ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ ↦ ?_
  · show Mapped _ (reg st.data .rdi) 24
    rw [hdi]; exact hdst.1.1
  · show NoWrap (reg st.data .rdi) 24
    rw [hdi]; exact hdst.1.2.1
  · show Apart (reg st.data .rdi) 24 _ _
    rw [hdi]
    exact apart_of_off (by decide) (by omega) hdst.1.2.1 hsn fun i hi ↦ (hdst.1.2.2 i hi).2
  · rw [hsi]; exact hbytes
  · rw [hlen, hdx]
  · rw [hlen]; exact hb2
  · rw [hlen, hsi]; exact hb3
  · rw [hlen, hsi]
    have hpos : 0 < n := hlen ▸ List.length_pos_iff.mpr hne
    exact apart_of_off hpos (by omega) hb3 hsn fun i hi ↦ (hb4 i hi).1
  have hs : SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ InRange (fr F m0 + BitVec.ofNat 64 o) 24 q ∨ scratch st.data S' q) := by
    rw [← hdi]
    exact h5
  have hG0 : ∀ q, InRange (fr F m0 + BitVec.ofNat 64 o) 24 q →
      (st.data.dmem.get? q).isSome ∧ ¬ Zone σ L st.data q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    refine ⟨hdst.1.1 i hi, ?_⟩
    rintro (hz | hz | hz)
    · exact (hdst.1.2.2 i hi).1 hz
    · exact not_isNone_of_isSome (hdst.1.1 i hi) hz
    · exact hob i hi hz
  have e := selfEff (G := InRange (fr F m0 + BitVec.ofNat 64 o) 24) hok hG0 (fun l hl i hi hp ↦
    hdst.2 l hl i hi hp) h3 (fun q hq ↦ hs q fun h' ↦ hq (h'.elim (fun h' ↦ .inr (.inl h')) .inl)) h4
  have hC := h.call c hS e h2 (L' := []) (by rw [List.append_nil]) [(o, 24)] [] (fun p hp ↦
    .inl ⟨_, List.mem_singleton_self _, hp⟩) ex' ws hf (by simp [hl]) (List.all_eq_true.mpr fun _ _ ↦ rfl) hsub
    fun _ h ↦ h
  rw [List.append_nil] at hC
  have hkeep : ∀ q, InBlks L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hs q fun h' ↦
    h'.elim (fun h' ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_off h'
      exact hob i hi hq) fun h' ↦ hok.2.2 q hq (hsc q h')
  have hm : Mapped st'.data.dmem (fr F m0 + BitVec.ofNat 64 o) 8 := fun i hi ↦ h3.2 _ (hdst.1.1 i (by omega))
  refine ⟨⟨h1.trans hpc.2, σ, hC⟩, h3.1, hkeep, _, wordAt_self hm, fun h0 ↦ ?_⟩
  have h0' : ProverAsm.Model.End.fieldOf st'.data.dmem (reg st.data .rdi) 0 = 0 := by
    show wordOf st'.data.dmem (reg st.data .rdi + BitVec.ofNat 64 0) 8 = 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hdi]
    exact h0
  have hv := strAt_of_valid hbytes (h7.mp h0')
  rw [hlen] at hv
  exact hv.of_agree fun i hi ↦ hkeep _ (hb4 i hi).2

end

end

end ProverAsm.Runtime.Topo.Inner
