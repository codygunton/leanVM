module

public import ProverAsm.Runtime.X64.Worker.Frm

/-!
# The C library's calls of `thread_start`

`Ok.setspecific`, `Ok.pself` and `Ok.setname`: the pthread calls; `Ok.memcpy`; `Ok.free`: the call that ends a segment,
after which the block's bytes are no longer the thread's.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)

public section

/-- What `memcpy` keeps. -/
theorem memcpy_same {S : Nat} {m m' : MachineData} (h : UpToScratch S MemcpyPost m m') :
    Saved m m' ∧ SameOutside m.dmem m'.dmem fun p ↦
      scratch m S p ∨ InRange (reg m .rdi) (reg m .rdx).toNat p := by
  obtain ⟨⟨d, hq, hs⟩, hk⟩ := h
  exact ⟨⟨hq.2.2.2.1, hk⟩, fun p hp ↦ (hs p fun h ↦ hp (.inl h)).trans (hq.2.2.1 p fun h ↦ hp (.inr h))⟩

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {S : Nat} {tb : BitVec 64} {Post : OneThread X → Prop}

omit [Host] in
/-- The stack's bytes below RSP. -/
theorem Stk.scr {m : MachineData} (hk : Stk M m S) {q : BitVec 64} (hq : scratch m S q) : M q := by
  have h1 := hk.le
  have h2 := hk.top
  refine hk.own q ?_
  rw [scratch_iff h1] at hq
  rw [scratchRet_iff h1 h2]
  omega

/-- **`pthread_setspecific`** of std's key. -/
theorem Ok.setspecific (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hT : rt.budget ≤ S)
    (hk : Stk M c.st.data S) (hpc : c.st.pc = Kraken.label! "pthread_setspecific") {v : BitVec 64}
    (hdi : reg c.st.data .rdi = v) (hv : v ≠ 0#64)
    (hw : ∀ x d, K x d → WordAt d (addrOf dtorsKeyLabel) 8 v.toNat)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Back M S c.st.data c'.st → (reg c'.st.data .rax).setWidth 32 = 0 →
      Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c :=
  h.run hs hK hk (Q := fun _ m' ↦ (reg m' .rax).setWidth 32 = 0)
    (.step _ _ (.inr (.inr (.inl (.inr (.inr (.inl ⟨S, c.rt, hT, hpc, h.rtPre hs hk.le hk.top hk.own, h.df, hk.align,
      .inr ⟨by rw [hdi]; exact hv, by rw [hdi]; exact hw _ _ h.know⟩, fun q hq ↦ ⟨.inl (hk.own q hq), hk.own q hq⟩,
      fun _ hq ↦ hq.elim, fun _ hq ↦ hq.elim, fun _ hs' ↦ hs'⟩)))))) fun _ hs' ↦ by
      obtain ⟨r1, r2, ⟨σ', h1, h2, h3, h4⟩, h5, h6⟩ := hs'
      exact .done _ ⟨r1, r2, ⟨σ', h1, h2, h3⟩, h5, h4.1, h6⟩)
    fun s c' hQ hc' ha hb ↦ cont c' hc' hb (by
      show (c'.st.data.regs.get64 .rax).setWidth 32 = 0
      rw [ha.regs]
      exact hQ)

/-- **`pthread_self`**. -/
theorem Ok.pself (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hT : rt.budget ≤ S)
    (hk : Stk M c.st.data S) (hpc : c.st.pc = Kraken.label! "pthread_self")
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Back M S c.st.data c'.st → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c :=
  h.run hs hK hk (Q := fun _ _ ↦ True)
    (.step _ _ (.inr (.inr (.inl (.inl ⟨S, c.rt, hT, hpc, h.rtPre hs hk.le hk.top hk.own, h.df, hk.align, trivial,
      fun q hq ↦ ⟨.inl (hk.own q hq), hk.own q hq⟩, fun _ hq ↦ hq.elim, fun _ hq ↦ hq.elim, fun _ hs' ↦ hs'⟩))))
      fun _ hs' ↦ by
      obtain ⟨r1, r2, ⟨σ', h1, h2, h3, h4⟩, h5, h6⟩ := hs'
      exact .done _ ⟨r1, r2, ⟨σ', h1, h2, h3⟩, h5, trivial, h6⟩)
    fun _ c' _ hc' _ hb ↦ cont c' hc' hb

/-- **`pthread_setname_np`**, the name in 16 of the thread's bytes at `a`, one of them zero. -/
theorem Ok.setname (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hT : rt.budget ≤ S)
    (hk : Stk M c.st.data S) (hpc : c.st.pc = Kraken.label! "pthread_setname_np") {a : BitVec 64}
    (hsi : reg c.st.data .rsi = a) (hnw : NoWrap a 16) (hown : ∀ i < 16, M (a + BitVec.ofNat 64 i))
    (hz : ∃ i < 16, c.st.data.dmem.get? (a + BitVec.ofNat 64 i) = some 0)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Back M S c.st.data c'.st → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  subst hsi
  refine h.run hs hK hk (Q := fun _ _ ↦ True)
    (.step _ _ (.inr (.inr (.inl (.inr (.inl ⟨S, c.rt, hT, hpc, h.rtPre hs hk.le hk.top hk.own, h.df, hk.align, ?_,
      fun q hq ↦ ⟨.inl (hk.own q hq), hk.own q hq⟩, fun q hq ↦ ?_, fun _ hq ↦ hq.elim, fun _ hs' ↦ hs'⟩)))))
      fun _ hs' ↦ by
      obtain ⟨r1, r2, ⟨σ', h1, h2, h3, h4⟩, h5, h6⟩ := hs'
      exact .done _ ⟨r1, r2, ⟨σ', h1, h2, h3⟩, h5, trivial, h6⟩)
    fun _ c' _ hc' _ hb ↦ cont c' hc' hb
  · exact ⟨fun i hi ↦ (h.mem _ (.inl (hown i hi))).1, hnw, hz⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact .inl (hown i hi)

/-- **`memcpy`** of `n` read-only bytes at `b` to the thread's bytes at `a`. -/
theorem Ok.memcpy (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hT : rt.budget ≤ S)
    (hk : Stk M c.st.data S) (hpc : c.st.pc = Kraken.label! "memcpy") {a b : BitVec 64} {n : Nat}
    (hdi : reg c.st.data .rdi = a)
    (hsi : reg c.st.data .rsi = b) (hdx : (reg c.st.data .rdx).toNat = n) (hn : 0 < n) (haw : NoWrap a n)
    (hbw : NoWrap b n) (hown : ∀ i < n, M (a + BitVec.ofNat 64 i))
    (hoff : ∀ i < n, ¬ scratchRet c.st.data S (a + BitVec.ofNat 64 i)) (hro : ∀ i < n, H.ro (b + BitVec.ofNat 64 i))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M S [(a, n)] c.st.data c'.st → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have h1 := hk.le
  have h2 := hk.top
  have hstk := (h.rtPre hs h1 h2 hk.own).1
  have hsw : NoWrap (rspOf c.st.data) 8 := h2
  have haM : ∀ q, InRange a n q → M q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact hown i hi
  have hbR : ∀ q, InRange b n q → H.ro q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact hro i hi
  have hpre : MemcpyPre c.st.data := by
    unfold MemcpyPre
    simp only [hdi, hsi, hdx]
    refine ⟨StackOk.mono hstk (Nat.zero_le _), fun i hi ↦ (h.mem _ (.inl (hown i hi))).1,
      fun i hi ↦ (h.mem _ (.inr (.inl (hro i hi)))).1, haw, hbw,
      apart_of_off hn hn haw hbw fun i hi hq ↦ (hs.ro _ (h.sub _ (hown i hi))).1 (hbR _ hq),
      apart_of_off hn (by decide) haw hsw fun i hi hq ↦ hoff i hi ?_⟩
    rw [Sym.inRange_iff hsw] at hq
    rw [scratchRet_iff h1 h2]
    omega
  refine h.cut hs hK (Q := RetOf (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) c.st.data)
    (.step _ _ (.inl (.inl (.inr (.inl (.inl ⟨S, hT, hpc, hpre, hstk, h.df, fun q hq ↦ ?_, fun q hq ↦ ?_,
      fun _ hs' ↦ hs'⟩)))))
      fun s hs' ↦ .done _ (.inr ⟨⟨c.rt, ?_⟩, hs'⟩)) fun s c' ⟨r1, r2, hu, _⟩ hc' ha ↦ ?_
  · rw [hsi, hdx] at hq
    exact hq.elim (fun hq ↦ .inr (hbR q hq)) fun hq ↦ .inl (hk.own q hq)
  · rw [hdi, hdx] at hq
    exact hq.elim (haM q) hk.scr
  · obtain ⟨-, -, hu, hdf⟩ := hs'
    obtain ⟨hsv, hso⟩ := memcpy_same hu
    rw [hdi, hdx] at hso
    exact h.adv_writes (fun q hq ↦ .inl hq) (fun q hq ↦ hs.got q (h.sub q hq)) hsv.2
      (fun q hq ↦ hso q fun h' ↦ hq (h'.elim hk.scr (haM q))) hdf
  · obtain ⟨hsv, hso⟩ := memcpy_same hu
    rw [hdi, hdx] at hso
    refine cont c' hc' ⟨ha.pc.trans r1, ?_, fun r hr ↦ ?_, fun q hq a1 a2 ↦ (ha.mem q hq).trans (hso q fun h' ↦
      h'.elim a1 fun h' ↦ a2 ⟨_, List.mem_singleton_self _, h'⟩)⟩
    · show c'.st.data.regs.get64 .rsp = _
      rw [ha.regs]
      exact r2
    · show c'.st.data.regs.get64 r = _
      rw [ha.regs]
      exact hsv.1 r hr

/-- **`free`** of the thread's block of `n` bytes at `a`, live since the start: its bytes are no longer the thread's. -/
theorem Ok.free (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hT : rt.budget ≤ S)
    (hk : Stk M c.st.data S) (hpc : c.st.pc = Kraken.label! "free") {a : BitVec 64} {n : Nat}
    (hdi : reg c.st.data .rdi = a) (ha0 : a ≠ 0#64) (hn : 0 < n) (haw : NoWrap a n) (hlive : (a, n) ∈ σ1.live)
    (hown : ∀ i < n, M (a + BitVec.ofNat 64 i))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 (fun q ↦ M q ∧ ¬ InRange a n q) K c' →
      Done (fun q ↦ M q ∧ ¬ InRange a n q) S [] c.st.data c'.st → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have haM : ∀ q, InRange a n q → M q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact hown i hi
  have hl : (a, n) ∈ c.rt.live := h.held _ hlive ⟨a + BitVec.ofNat 64 0, inRange_at haw hn, .inl (hown 0 hn)⟩
  have hpre : FreePre rt S c.rt n c.st.data := by
    refine ⟨h.rtPre hs hk.le hk.top hk.own, .inr ?_⟩
    rw [hdi]
    exact ⟨hl, fun i hi ↦ (h.mem _ (.inl (hown i hi))).1, haw⟩
  refine .step _ (fun c' ↦ Runs rt Pk tb H I J Post c') ⟨⟨fun q ↦ M q ∨ H.ro q, M⟩, fun q hq ↦ ?_,
    fun q hq ↦ ⟨?_, ?_⟩, fun q hq ↦ (h.mine q).mpr hq, .done _ (.inr (.inr (.inr (.inr ⟨S, c.rt, n, ⟨hT, hs.pre _⟩,
    hpc, hpre, h.df,
      fun q hq ↦ ?_, fun s ⟨r1, r2, ⟨σ', hor, hh⟩, hdf⟩ ↦ ?_⟩))))⟩ fun _ h ↦ h
  · exact h.mem q (hq.elim (fun h ↦ h.imp id .inl) .inl)
  · exact hq.imp (h.mine q).mpr id
  · rcases hq with hq | hq
    · exact fun hi ↦ hs.got q (h.sub q hq) "__tls_get_addr" (by simp [runtimeSyms]) _ hi (by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        simp [InRange])
    · exact hs.slot q hq
  · rw [hdi] at hq
    have : M q := hq.elim (hk.own q) fun hq ↦ haM q hq.2
    exact ⟨.inl this, this⟩
  · rw [hdi] at hor ⊢
    obtain ⟨hp, hlv⟩ : RtPost rt S c.rt σ' (InRange a n) c.st.data s.data ∧ σ'.live = c.rt.live.erase (a, n) := by
      rcases hor with ⟨h0, -⟩ | ⟨-, h1, h2⟩
      · exact absurd h0 ha0
      · exact ⟨h1, h2⟩
    have hfr : Freed (fun q ↦ a ≠ 0 ∧ InRange a n q) c.rt.live σ'.live :=
      ⟨[(a, n)], fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact hl, hlv, fun q ↦
        ⟨fun hq ↦ ⟨_, List.mem_singleton_self _, hq.2⟩, fun ⟨b, hb, hq⟩ ↦ ⟨ha0, by rwa [List.mem_singleton.mp hb] at
        hq⟩⟩⟩
    have hadv : Adv rt M (fun q ↦ a ≠ 0 ∧ InRange a n q) c s σ' := by
      refine ⟨⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1⟩, hp.1.2, fun q hq ↦ hp.2.2.2.1 q fun h' ↦ hq ?_, fun q hq ↦
        (hp.2.2.2.2.1 q hq).imp id (.imp id fun h' ↦ ⟨ha0, h'⟩), hfr, hh, hdf, hp.2.2.2.2.2.2⟩
      rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inr (hk.scr h'))
      · exact .inr (.inr (haM q h'))
      · exact .inr (.inl h')
    have hsame : ∀ q, H.atom q → s.data.dmem.get? q = c.st.data.dmem.get? q := fun q hq ↦
      h.get_eq hadv (.inr (.inr hq)) fun hm ↦ (hs.ro q (h.sub q hm)).2 hq
    refine ⟨σ', fun _ ↦ False, ⟨hadv.rt, hadv.own, hadv.live, hadv.hole, fun q hq ↦ (h.mine q).mpr (haM q hq.2),
      h.changed hadv fun q hq ↦ .inl hq, hs.guar _ _ hsame, fun _ hn ↦ hn.elim, fun _ hn ↦ hn.elim⟩, fun c' hi ↦ ?_⟩
    have hk' : K c.aux s.data.dmem := hK.own _ _ _ h.know hsame
    obtain ⟨hc', hc2⟩ := (h.adv hs hadv (M' := fun q ↦ M q ∧ ¬ InRange a n q) (fun q hq ↦ .inl hq)
      (fun q hq ↦ haM q hq.2)
      (fun q ↦ and_congr_right fun _ ↦ not_congr ⟨fun h' ↦ ⟨ha0, h'⟩, And.right⟩) hk' fun _ hn ↦ hn.elim).turn hs hK hi
    refine ⟨hK.seen _ _ hc'.know, cont c' hc' ⟨hc2.pc.trans r1, ?_, fun r hr ↦ ?_, fun q hq a1 _ ↦ (hc2.mem q hq).trans
      (hp.2.2.2.1 q fun h' ↦ ?_)⟩⟩
    · show c'.st.data.regs.get64 .rsp = _
      rw [hc2.regs]
      exact r2
    · show c'.st.data.regs.get64 r = _
      rw [hc2.regs]
      exact hp.1.1 r hr
    · rcases h' with h' | h' | h' | h'
      · exact (h.mem q (.inl hq.1)).2 h'
      · exact a1 h'
      · exact hq.2 h'
      · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (h.mem q (.inl hq.1)).1 h'

end

end

end ProverAsm.Runtime.Worker
