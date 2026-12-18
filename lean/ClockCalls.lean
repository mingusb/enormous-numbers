import ClockMachine

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

variable {r : Nat}

theorem safeCall00 {A : Type 0} {B : Type 0} (ha : Known.{16,2} palette A (r+96))
    (hb : Known.{16,2} palette B (r+96)) : Safe r (call.{0,0} A B) := by
  apply safeBinary
  intro f x n pf px I s c m env
  apply onSuccess
  intro h
  obtain ⟨g,v,hg,hv⟩ := applyWorks.{0,0} (A:=A) (B:=B) (f:=fun i => f (c i)) (x:=fun i => x (c i)) h
  have u := (pf env).low hg
  have t := (px env).low hv
  have ans := makeApp.{16,1,1,_} (Y:=fun _ _ => B) (m:=m+n+r+96) app1_1
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega)) (t.up (by omega))
  have eq : (fun i => Dovetail.Code.read (A → B) (f (c i)) (fun a =>
      Dovetail.Code.read A (x (c i)) (fun b => tag.{0} (a b)))) = fun i => tag.{0} (g i (v i)) :=
    funext fun i => by rw [hg, readTag.{0}, hv, readTag.{0}]
  rw [eq]
  exact carries0 (ans.up (by omega))

theorem safeClose00 {A : Type 0} {B : Type 0} (ha : Known.{16,2} palette A (r+96))
    (hb : Known.{16,2} palette B (r+96)) : Safe r (close.{0,0} A B) := by
  apply safeUnary
  intro f n pf I s c m env
  change Carries s (fun i => enclosed A B f (c i)) _
  apply onSuccess
  intro h
  obtain ⟨g,hg,eq⟩ := closeWorks.{0,0} (A:=A) (B:=B) (c:=c) (f:=f) h
  have u := (pf (env.add0 A)).low (f:=fun t => g t.1 t.2) fun t => hg t.1 t.2
  have ans := makeFn.{16,1,1,_} (Y:=fun _ _ => B) (f:=g) (m:=m+n+r+96) lam1_1
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega))
  rw [eq]
  exact carries0 (ans.up (by omega))

theorem safeCall09 {A : Type 0} {B : Type 9} (ha : Known.{16,2} palette A (r+96))
    (hb : Known.{16,11} palette B (r+96)) : Safe r (call.{0,9} A B) := by
  apply safeBinary
  intro f x n pf px I s c m env
  apply onSuccess
  intro h
  obtain ⟨g,v,hg,hv⟩ := applyWorks.{0,9} (A:=A) (B:=B) (f:=fun i => f (c i)) (x:=fun i => x (c i)) h
  have u := (pf env).high hg
  have t := (px env).low hv
  have ans := makeApp.{16,1,10,_} (Y:=fun _ _ => B) (m:=m+n+r+96) app1_10
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega)) (t.up (by omega))
  have eq : (fun i => Dovetail.Code.read (A → B) (f (c i)) (fun a =>
      Dovetail.Code.read A (x (c i)) (fun b => tag.{9} (a b)))) = fun i => tag.{9} (g i (v i)) :=
    funext fun i => by rw [hg, readTag.{9}, hv, readTag.{0}]
  rw [eq]
  exact carries9 (ans.up (by omega))

theorem safeClose09 {A : Type 0} {B : Type 9} (ha : Known.{16,2} palette A (r+96))
    (hb : Known.{16,11} palette B (r+96)) : Safe r (close.{0,9} A B) := by
  apply safeUnary
  intro f n pf I s c m env
  change Carries s (fun i => enclosed A B f (c i)) _
  apply onSuccess
  intro h
  obtain ⟨g,hg,eq⟩ := closeWorks.{0,9} (A:=A) (B:=B) (c:=c) (f:=f) h
  have u := (pf (env.add0 A)).high (f:=fun t => g t.1 t.2) fun t => hg t.1 t.2
  have ans := makeFn.{16,1,10,_} (Y:=fun _ _ => B) (f:=g) (m:=m+n+r+96) lam1_10
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega))
  rw [eq]
  exact carries9 (ans.up (by omega))

theorem safeCall90 {A : Type 9} {B : Type 0} (ha : Known.{16,11} palette A (r+96))
    (hb : Known.{16,2} palette B (r+96)) : Safe r (call.{9,0} A B) := by
  apply safeBinary
  intro f x n pf px I s c m env
  apply onSuccess
  intro h
  obtain ⟨g,v,hg,hv⟩ := applyWorks.{9,0} (A:=A) (B:=B) (f:=fun i => f (c i)) (x:=fun i => x (c i)) h
  have u := (pf env).high hg
  have t := (px env).high hv
  have ans := makeApp.{16,10,1,_} (Y:=fun _ _ => B) (m:=m+n+r+96) app10_1
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega)) (t.up (by omega))
  have eq : (fun i => Dovetail.Code.read (A → B) (f (c i)) (fun a =>
      Dovetail.Code.read A (x (c i)) (fun b => tag.{0} (a b)))) = fun i => tag.{0} (g i (v i)) :=
    funext fun i => by rw [hg, readTag.{9}, hv, readTag.{9}]
  rw [eq]
  exact carries0 (ans.up (by omega))

theorem safeClose90 {A : Type 9} {B : Type 0} (ha : Known.{16,11} palette A (r+96))
    (hb : Known.{16,2} palette B (r+96)) : Safe r (close.{9,0} A B) := by
  apply safeUnary
  intro f n pf I s c m env
  change Carries s (fun i => enclosed A B f (c i)) _
  apply onSuccess
  intro h
  obtain ⟨g,hg,eq⟩ := closeWorks.{9,0} (A:=A) (B:=B) (c:=c) (f:=f) h
  have u := (pf (env.add9 A)).low (f:=fun t => g t.1 t.2) fun t => hg t.1 t.2
  have ans := makeFn.{16,10,1,_} (Y:=fun _ _ => B) (f:=g) (m:=m+n+r+96) lam10_1
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega))
  rw [eq]
  exact carries9 (ans.up (by omega))

theorem safeCall99 {A : Type 9} {B : Type 9} (ha : Known.{16,11} palette A (r+96))
    (hb : Known.{16,11} palette B (r+96)) : Safe r (call.{9,9} A B) := by
  apply safeBinary
  intro f x n pf px I s c m env
  apply onSuccess
  intro h
  obtain ⟨g,v,hg,hv⟩ := applyWorks.{9,9} (A:=A) (B:=B) (f:=fun i => f (c i)) (x:=fun i => x (c i)) h
  have u := (pf env).high hg
  have t := (px env).high hv
  have ans := makeApp.{16,10,10,_} (Y:=fun _ _ => B) (m:=m+n+r+96) app10_10
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega)) (t.up (by omega))
  have eq : (fun i => Dovetail.Code.read (A → B) (f (c i)) (fun a =>
      Dovetail.Code.read A (x (c i)) (fun b => tag.{9} (a b)))) = fun i => tag.{9} (g i (v i)) :=
    funext fun i => by rw [hg, readTag.{9}, hv, readTag.{9}]
  rw [eq]
  exact carries9 (ans.up (by omega))

theorem safeClose99 {A : Type 9} {B : Type 9} (ha : Known.{16,11} palette A (r+96))
    (hb : Known.{16,11} palette B (r+96)) : Safe r (close.{9,9} A B) := by
  apply safeUnary
  intro f n pf I s c m env
  change Carries s (fun i => enclosed A B f (c i)) _
  apply onSuccess
  intro h
  obtain ⟨g,hg,eq⟩ := closeWorks.{9,9} (A:=A) (B:=B) (c:=c) (f:=f) h
  have u := (pf (env.add9 A)).high (f:=fun t => g t.1 t.2) fun t => hg t.1 t.2
  have ans := makeFn.{16,10,10,_} (Y:=fun _ _ => B) (f:=g) (m:=m+n+r+96) lam10_10
    ((ha.use s).up (by omega))
    ((hb.use _).up (by omega))
    (u.up (by omega))
  rw [eq]
  exact carries9 (ans.up (by omega))

end
end ReturnLaw.Transfer
