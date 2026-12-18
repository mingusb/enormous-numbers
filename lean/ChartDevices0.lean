import ClockPins

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

namespace Chart

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem devices0 : Inventory (Dovetail.Code.devices.take 40) := by
  have v0 := l0_25.use bare
  have v1 := l0_26.use bare
  have v19 := l0_20.use bare
  have v20 := l0_21.use bare
  have v21 := l0_22.use bare
  have v22 := l0_23.use bare
  have v337 := l0_9.use bare
  have v487 := localInput.{16,10,_} v337
  have v710 := l0_9.use (opened.{16,10,_} v337)
  have v1101 := l0_15.use bare
  have v1244 := l0_1.use bare
  have v1245 := l0_9.use (opened.{16,2,_} v1244)
  have v1246 := l8_0_0.use bare
  have v1247 := appRule.{16,2,10,_} app2_10 v1244 v1245 v1246 v1101
  have v1323 := l0_1.use (opened.{16,2,_} v1244)
  have v1326 := localInput.{16,2,_} v1244
  have v1327 := appRule.{16,2,10,_} app2_10 v1323 (l0_9.use (opened.{16,2,_} v1323)) (l8_0_0.use (opened.{16,2,_} v1244)) v1326
  have v1329 := piRule.{16,9,1,_} pi9_1 v1327 (liftInput.{16,2,9,_} v1326 v1327)
  have v1331 := appRule.{16,2,9,_} app2_9 v1244 v1329 (l8_0_2.use bare) v1101
  have v1987 := l0_0.use bare
  have v1988 := appRule.{16,2,10,_} app2_10 v1244 v1245 v1246 v1987
  have v3051 := adapt.{16,10,_} v1247 (opened.{16,1,_} v1101)
  have v3054 := piRule.{16,9,10,_} pi9_10 v487 (l0_49.use (opened.{16,9,_} v487))
  have v3055 := l0_52.use bare
  have v3058 := l0_15.use (opened.{16,1,_} v1101)
  have v3059 := adapt.{16,10,_} v1247 (opened.{16,1,_} v3058)
  have v3061 := piRule.{16,1,9,_} pi1_9 v1326 (liftInput.{16,10,1,_} v1327 v1326)
  have v3063 := appRule.{16,2,9,_} app2_9 v1244 v3061 (l8_0_1.use bare) v1101
  have v3064 := adapt.{16,9,_} v3063 (opened.{16,1,_} v1101)
  have v3066 := appRule.{16,1,9,_} app1_9 v3058 v3059 v3064 (localInput.{16,1,_} v1101)
  have v3087 := l0_16.use bare
  have v3089 := appRule.{16,2,10,_} app2_10 v1244 v1245 v1246 v3087
  have v3102 := l0_18.use bare
  have v3104 := appRule.{16,2,10,_} app2_10 v1244 v1245 v1246 v3102
  have v3117 := l0_17.use bare
  have v3119 := appRule.{16,2,10,_} app2_10 v1244 v1245 v1246 v3117
  have v3460 := appRule.{16,10,10,_} app10_10 v710 (l0_9.use (opened.{16,10,_} v710)) (l10_0.use (opened.{16,10,_} v337)) v487
  have v3657 := l0_15.use (opened.{16,10,_} v337)
  have v4129 := l0_19.use bare
  have v4130 := appRule.{16,2,10,_} app2_10 v1244 v1245 v1246 v4129
  have v4131 := adapt.{16,11,_} v337 (opened.{16,2,_} v1244)
  have v4132 := appRule.{16,2,10,_} app2_10 v1244 v4131 v1246 v3102
  have v4134 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4132
  have v4135 := adapt.{16,10,_} v4132 (opened.{16,1,_} v3102)
  have v4136 := adapt.{16,11,_} v337 (opened.{16,2,_} v1323)
  have v4137 := adapt.{16,10,_} v1246 (opened.{16,2,_} v1244)
  have v4138 := appRule.{16,2,10,_} app2_10 v1323 v4136 v4137 v1326
  have v4140 := piRule.{16,1,9,_} pi1_9 v1326 (liftInput.{16,10,1,_} v4138 v1326)
  have v4141 := localInput.{16,2,_} v1323
  have v4142 := l0_1.use (opened.{16,2,_} v1323)
  have v4145 := appRule.{16,2,10,_} app2_10 v4142 (l0_9.use (opened.{16,2,_} v4142)) (l8_0_0.use (opened.{16,2,_} v1323)) v4141
  have v4147 := piRule.{16,1,9,_} pi1_9 v4141 (liftInput.{16,10,1,_} v4145 v4141)
  have v4149 := appRule.{16,2,9,_} app2_9 v1323 v4147 (l8_0_1.use (opened.{16,2,_} v1244)) v1326
  have v4150 := bindRule.{16,2,9,_} lam2_9 v1244 v3061 v4149
  have v4151 := appRule.{16,2,9,_} app2_9 v1244 v4140 v4150 v3102
  have v4152 := l0_24.use bare
  have v4153 := appRule.{16,1,9,_} app1_9 v3102 v4135 v4151 v4152
  have v4154 := appRule.{16,9,10,_} app9_10 v4132 (l0_49.use (opened.{16,9,_} v4132)) v4134 v4153
  have v4155 := appRule.{16,2,10,_} app2_10 v1244 v4131 v1246 v3087
  have v4156 := l0_49.use (opened.{16,9,_} v4155)
  have v4157 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4155
  have v4158 := adapt.{16,10,_} v4155 (opened.{16,1,_} v3087)
  have v4159 := appRule.{16,2,9,_} app2_9 v1244 v4140 v4150 v3087
  have v4160 := appRule.{16,1,9,_} app1_9 v3087 v4158 v4159 v21
  have v4161 := appRule.{16,9,10,_} app9_10 v4155 v4156 v4157 v4160
  have v4162 := appRule.{16,1,9,_} app1_9 v3087 v4158 v4159 v22
  have v4163 := appRule.{16,9,10,_} app9_10 v4155 v4156 v4157 v4162
  have v4164 := appRule.{16,2,10,_} app2_10 v1244 v4131 v1246 v1101
  have v4165 := l0_49.use (opened.{16,9,_} v4164)
  have v4166 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4164
  have v4167 := adapt.{16,10,_} v4164 (opened.{16,1,_} v1101)
  have v4168 := appRule.{16,2,9,_} app2_9 v1244 v4140 v4150 v1101
  have v4169 := appRule.{16,1,9,_} app1_9 v1101 v4167 v4168 v0
  have v4170 := appRule.{16,9,10,_} app9_10 v4164 v4165 v4166 v4169
  have v4171 := appRule.{16,1,9,_} app1_9 v1101 v4167 v4168 v1
  have v4172 := appRule.{16,9,10,_} app9_10 v4164 v4165 v4166 v4171
  have v4173 := appRule.{16,2,10,_} app2_10 v1244 v4131 v1246 v1987
  have v4174 := l0_49.use (opened.{16,9,_} v4173)
  have v4175 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4173
  have v4176 := adapt.{16,10,_} v4173 (opened.{16,1,_} v1987)
  have v4177 := appRule.{16,2,9,_} app2_9 v1244 v4140 v4150 v1987
  have v4178 := appRule.{16,1,9,_} app1_9 v1987 v4176 v4177 v19
  have v4179 := appRule.{16,9,10,_} app9_10 v4173 v4174 v4175 v4178
  have v4180 := appRule.{16,1,9,_} app1_9 v1987 v4176 v4177 v20
  have v4181 := appRule.{16,9,10,_} app9_10 v4173 v4174 v4175 v4180
  have v4182 := adapt.{16,10,_} v4164 (opened.{16,9,_} v4164)
  have v4183 := piRule.{16,9,9,_} pi9_9 v4164 v4182
  have v4184 := l0_49.use (opened.{16,9,_} v4183)
  have v4185 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4183
  have v4186 := l0_15.use (opened.{16,9,_} v4164)
  have v4187 := adapt.{16,10,_} v4164 (opened.{16,1,_} v4186)
  have v4188 := adapt.{16,9,_} v4168 (opened.{16,9,_} v4164)
  have v4189 := l0_15.use (opened.{16,1,_} v4186)
  have v4191 := l0_15.use (opened.{16,9,_} v4182)
  have v4193 := piRule.{16,9,1,_} pi9_1 v4138 (liftInput.{16,2,9,_} v1326 v4138)
  have v4195 := piRule.{16,9,1,_} pi9_1 v4145 (liftInput.{16,2,9,_} v4141 v4145)
  have v4197 := appRule.{16,2,9,_} app2_9 v1323 v4195 (l8_0_2.use (opened.{16,2,_} v1244)) v1326
  have v4198 := bindRule.{16,2,9,_} lam2_9 v1244 v1329 v4197
  have v4199 := appRule.{16,2,9,_} app2_9 v1244 v4193 v4198 v1101
  have v4200 := adapt.{16,9,_} v4199 (opened.{16,9,_} v4164)
  have v4202 := appRule.{16,9,1,_} app9_1 v4182 v4191 v4200 (localInput.{16,9,_} v4164)
  have v4203 := appRule.{16,1,1,_} app1_1 v4186 v4189 (l0_28.use (opened.{16,9,_} v4164)) v4202
  have v4204 := appRule.{16,1,9,_} app1_9 v4186 v4187 v4188 v4203
  have v4205 := bindRule.{16,9,9,_} lam9_9 v4164 v4182 v4204
  have v4206 := appRule.{16,9,10,_} app9_10 v4183 v4184 v4185 v4205
  have v4208 := appRule.{16,1,1,_} app1_1 v4186 v4189 (l0_29.use (opened.{16,9,_} v4164)) v4202
  have v4209 := appRule.{16,1,9,_} app1_9 v4186 v4187 v4188 v4208
  have v4210 := bindRule.{16,9,9,_} lam9_9 v4164 v4182 v4209
  have v4211 := appRule.{16,9,10,_} app9_10 v4183 v4184 v4185 v4210
  have v4212 := adapt.{16,10,_} v4183 (opened.{16,9,_} v4164)
  have v4213 := piRule.{16,9,9,_} pi9_9 v4164 v4212
  have v4214 := l0_49.use (opened.{16,9,_} v4213)
  have v4215 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4213
  have v4216 := adapt.{16,10,_} v4164 (opened.{16,9,_} v4182)
  have v4217 := adapt.{16,10,_} v4164 (opened.{16,1,_} v4191)
  have v4218 := adapt.{16,9,_} v4168 (opened.{16,9,_} v4182)
  have v4219 := l0_15.use (opened.{16,1,_} v4191)
  have v4220 := piRule.{16,1,1,_} pi1_1 v1101 v3058
  have v4222 := adapt.{16,2,_} v4220 (opened.{16,1,_} v4186)
  have v4224 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_30.use (opened.{16,9,_} v4164)) v4202
  have v4227 := adapt.{16,9,_} v4199 (opened.{16,9,_} v4182)
  have v4229 := appRule.{16,9,1,_} app9_1 v4216 (l0_15.use (opened.{16,9,_} v4216)) v4227 (localInput.{16,9,_} v4182)
  have v4230 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4224 v4182) v4229
  have v4231 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4230
  have v4232 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4231
  have v4233 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4232
  have v4234 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4233
  have v4236 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_31.use (opened.{16,9,_} v4164)) v4202
  have v4238 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4236 v4182) v4229
  have v4239 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4238
  have v4240 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4239
  have v4241 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4240
  have v4242 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4241
  have v4244 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_32.use (opened.{16,9,_} v4164)) v4202
  have v4246 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4244 v4182) v4229
  have v4247 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4246
  have v4248 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4247
  have v4249 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4248
  have v4250 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4249
  have v4252 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_33.use (opened.{16,9,_} v4164)) v4202
  have v4254 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4252 v4182) v4229
  have v4255 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4254
  have v4256 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4255
  have v4257 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4256
  have v4258 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4257
  have v4260 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_34.use (opened.{16,9,_} v4164)) v4202
  have v4262 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4260 v4182) v4229
  have v4263 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4262
  have v4264 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4263
  have v4265 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4264
  have v4266 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4265
  have v4268 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_35.use (opened.{16,9,_} v4164)) v4202
  have v4270 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4268 v4182) v4229
  have v4271 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4270
  have v4272 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4271
  have v4273 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4272
  have v4274 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4273
  have v4276 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_39.use (opened.{16,9,_} v4164)) v4202
  have v4278 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4276 v4182) v4229
  have v4279 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4278
  have v4280 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4279
  have v4281 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4280
  have v4282 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4281
  have v4284 := appRule.{16,1,1,_} app1_1 v4186 v4222 (l0_38.use (opened.{16,9,_} v4164)) v4202
  have v4286 := appRule.{16,1,1,_} app1_1 v4191 v4219 (liftInput.{16,1,9,_} v4284 v4182) v4229
  have v4287 := appRule.{16,1,9,_} app1_9 v4191 v4217 v4218 v4286
  have v4288 := bindRule.{16,9,9,_} lam9_9 v4182 v4216 v4287
  have v4289 := bindRule.{16,9,9,_} lam9_9 v4164 v4212 v4288
  have v4290 := appRule.{16,9,10,_} app9_10 v4213 v4214 v4215 v4289
  have v4291 := adapt.{16,10,_} v4173 (opened.{16,9,_} v4164)
  have v4292 := piRule.{16,9,9,_} pi9_9 v4164 v4291
  have v4293 := adapt.{16,10,_} v4292 (opened.{16,9,_} v4164)
  have v4294 := piRule.{16,9,9,_} pi9_9 v4164 v4293
  have v4295 := l0_49.use (opened.{16,9,_} v4294)
  have v4296 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4294
  have v4297 := adapt.{16,10,_} v4173 (opened.{16,9,_} v4182)
  have v4298 := l0_0.use (opened.{16,9,_} v4182)
  have v4299 := adapt.{16,10,_} v4173 (opened.{16,1,_} v4298)
  have v4301 := adapt.{16,9,_} v4177 (opened.{16,9,_} v4182)
  have v4302 := l0_0.use (opened.{16,1,_} v4191)
  have v4304 := piRule.{16,1,1,_} pi1_1 v1101 (l0_0.use (opened.{16,1,_} v1101))
  have v4306 := adapt.{16,2,_} v4304 (opened.{16,1,_} v4186)
  have v4307 := l0_36.use (opened.{16,9,_} v4164)
  have v4308 := appRule.{16,1,1,_} app1_1 v4186 v4306 v4307 v4203
  have v4310 := appRule.{16,1,1,_} app1_1 v4191 v4302 (liftInput.{16,1,9,_} v4308 v4182) v4229
  have v4311 := appRule.{16,1,9,_} app1_9 v4298 v4299 v4301 v4310
  have v4312 := bindRule.{16,9,9,_} lam9_9 v4182 v4297 v4311
  have v4313 := bindRule.{16,9,9,_} lam9_9 v4164 v4293 v4312
  have v4314 := appRule.{16,9,10,_} app9_10 v4294 v4295 v4296 v4313
  have v4315 := appRule.{16,1,1,_} app1_1 v4186 v4306 v4307 v4202
  have v4317 := appRule.{16,1,1,_} app1_1 v4191 v4302 (liftInput.{16,1,9,_} v4315 v4182) v4229
  have v4318 := appRule.{16,1,9,_} app1_9 v4298 v4299 v4301 v4317
  have v4319 := bindRule.{16,9,9,_} lam9_9 v4182 v4297 v4318
  have v4320 := bindRule.{16,9,9,_} lam9_9 v4164 v4293 v4319
  have v4321 := appRule.{16,9,10,_} app9_10 v4294 v4295 v4296 v4320
  have v4322 := adapt.{16,10,_} v4155 (opened.{16,9,_} v4173)
  have v4323 := piRule.{16,9,9,_} pi9_9 v4173 v4322
  have v4325 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4323
  have v4326 := l0_16.use (opened.{16,9,_} v4173)
  have v4327 := adapt.{16,10,_} v4155 (opened.{16,1,_} v4326)
  have v4328 := adapt.{16,9,_} v4159 (opened.{16,9,_} v4173)
  have v4329 := l0_0.use (opened.{16,9,_} v4173)
  have v4332 := adapt.{16,10,_} v4173 (opened.{16,9,_} v4173)
  have v4334 := appRule.{16,2,9,_} app2_9 v1244 v4193 v4198 v1987
  have v4335 := adapt.{16,9,_} v4334 (opened.{16,9,_} v4173)
  have v4337 := appRule.{16,9,1,_} app9_1 v4332 (l0_0.use (opened.{16,9,_} v4332)) v4335 (localInput.{16,9,_} v4173)
  have v4338 := appRule.{16,1,2,_} app1_2 v4329 (l0_1.use (opened.{16,1,_} v4329)) (l0_46.use (opened.{16,9,_} v4173)) v4337
  have v4340 := l0_0.use (opened.{16,1,_} v4329)
  have v4344 := appRule.{16,1,2,_} app1_2 v4340 (l0_1.use (opened.{16,1,_} v4340)) (l0_46.use (opened.{16,1,_} v4329)) (localInput.{16,1,_} v4329)
  have v4346 := piRule.{16,1,1,_} pi1_1 v4344 (l0_16.use (opened.{16,1,_} v4344))
  have v4348 := appRule.{16,1,1,_} app1_1 v4329 v4346 (l0_48.use (opened.{16,9,_} v4173)) v4337
  have v4350 := appRule.{16,1,1,_} app1_1 v4329 v4344 (l0_47.use (opened.{16,9,_} v4173)) v4337
  have v4351 := appRule.{16,1,1,_} app1_1 v4338 (l0_16.use (opened.{16,1,_} v4338)) v4348 v4350
  have v4352 := appRule.{16,1,9,_} app1_9 v4326 v4327 v4328 v4351
  have v4353 := bindRule.{16,9,9,_} lam9_9 v4173 v4322 v4352
  have v4354 := appRule.{16,9,10,_} app9_10 v4323 (l0_49.use (opened.{16,9,_} v4323)) v4325 v4353
  have v4355 := appRule.{16,10,10,_} app10_10 v337 v710 (l10_0.use bare) v1247
  have v4356 := adapt.{16,10,_} v4355 (opened.{16,9,_} v1247)
  have v4357 := piRule.{16,9,9,_} pi9_9 v1247 v4356
  have v4359 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4357
  have v4361 := appRule.{16,2,2,_} app2_2 v1244 v1323 (l2_0.use bare) v1101
  have v4362 := adapt.{16,2,_} v4361 (opened.{16,9,_} v1247)
  have v4363 := adapt.{16,10,_} v4355 (opened.{16,1,_} v4362)
  have v4364 := piRule.{16,1,9,_} pi1_9 v1101 v3051
  have v4365 := adapt.{16,10,_} v4355 (opened.{16,1,_} v4361)
  have v4366 := piRule.{16,1,9,_} pi1_9 v4361 v4365
  have v4367 := adapt.{16,10,_} v4366 (opened.{16,9,_} v4364)
  have v4369 := piRule.{16,1,9,_} pi1_9 v3657 (liftInput.{16,10,1,_} v487 v3657)
  have v4370 := adapt.{16,2,_} v4361 (opened.{16,10,_} v337)
  have v4372 := piRule.{16,1,9,_} pi1_9 v4370 (liftInput.{16,10,1,_} v3460 v4370)
  have v4374 := piRule.{16,9,9,_} pi9_9 v4369 (liftInput.{16,10,9,_} v4372 v4369)
  have v4375 := liftInput.{16,2,10,_} v1326 v1245
  have v4376 := localInput.{16,10,_} v1245
  have v4378 := piRule.{16,1,9,_} pi1_9 v4375 (liftInput.{16,10,1,_} v4376 v4375)
  have v4380 := appRule.{16,2,2,_} app2_2 v1323 v4142 (l2_0.use (opened.{16,2,_} v1244)) v1326
  have v4381 := liftInput.{16,2,10,_} v4380 v1245
  have v4382 := l0_9.use (opened.{16,10,_} v1245)
  have v4385 := appRule.{16,10,10,_} app10_10 v4382 (l0_9.use (opened.{16,10,_} v4382)) (l10_0.use (opened.{16,10,_} v1245)) v4376
  have v4387 := piRule.{16,1,9,_} pi1_9 v4381 (liftInput.{16,10,1,_} v4385 v4381)
  have v4389 := piRule.{16,9,9,_} pi9_9 v4378 (liftInput.{16,10,9,_} v4387 v4378)
  have v4390 := piRule.{16,10,9,_} pi10_9 v1245 v4389
  have v4392 := appRule.{16,2,10,_} app2_10 v1244 v4390 (l0_8_14.use bare) v1101
  have v4393 := appRule.{16,10,9,_} app10_9 v337 v4374 v4392 v1247
  have v4394 := bindRule.{16,1,9,_} lam1_9 v1101 v3051 v3066
  have v4395 := appRule.{16,9,9,_} app9_9 v4364 v4367 v4393 v4394
  have v4396 := adapt.{16,9,_} v4395 (opened.{16,9,_} v1247)
  have v4397 := l0_15.use (opened.{16,9,_} v1247)
  have v4398 := adapt.{16,2,_} v4361 (opened.{16,1,_} v4397)
  have v4400 := adapt.{16,10,_} v1247 (opened.{16,9,_} v1247)
  have v4402 := adapt.{16,9,_} v1331 (opened.{16,9,_} v1247)
  have v4404 := appRule.{16,9,1,_} app9_1 v4400 (l0_15.use (opened.{16,9,_} v4400)) v4402 (localInput.{16,9,_} v1247)
  have v4405 := appRule.{16,1,1,_} app1_1 v4397 v4398 (l0_40.use (opened.{16,9,_} v1247)) v4404
  have v4406 := appRule.{16,1,9,_} app1_9 v4362 v4363 v4396 v4405
  have v4407 := bindRule.{16,9,9,_} lam9_9 v1247 v4356 v4406
  have v4408 := appRule.{16,9,10,_} app9_10 v4357 (l0_49.use (opened.{16,9,_} v4357)) v4359 v4407
  have v4409 := l0_2.use bare
  have v4410 := adapt.{16,11,_} v337 (opened.{16,3,_} v4409)
  have v4411 := l8_1_0.use bare
  have v4412 := piRule.{16,2,2,_} pi2_2 v1244 v1323
  have v4414 := localInput.{16,3,_} v4409
  have v4416 := piRule.{16,2,2,_} pi2_2 v4414 (l0_1.use (opened.{16,2,_} v4414))
  have v4418 := piRule.{16,2,3,_} pi2_3 v4416 (l0_2.use (opened.{16,2,_} v4416))
  have v4420 := appRule.{16,3,3,_} app3_3 v4409 v4418 (l1_0_10.use bare) v1244
  have v4421 := bindRule.{16,2,2,_} lam2_2 v1244 v1323 v1326
  have v4422 := appRule.{16,2,3,_} app2_3 v4412 (l0_2.use (opened.{16,2,_} v4412)) v4420 v4421
  have v4423 := appRule.{16,3,10,_} app3_10 v4409 v4410 v4411 v4422
  have v4424 := adapt.{16,10,_} v4423 (opened.{16,9,_} v4164)
  have v4425 := piRule.{16,9,9,_} pi9_9 v4164 v4424
  have v4427 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4425
  have v4428 := adapt.{16,3,_} v4422 (opened.{16,9,_} v4164)
  have v4429 := adapt.{16,10,_} v4423 (opened.{16,2,_} v4428)
  have v4430 := l0_2.use (opened.{16,3,_} v4409)
  have v4431 := adapt.{16,11,_} v337 (opened.{16,3,_} v4430)
  have v4432 := adapt.{16,10,_} v4411 (opened.{16,3,_} v4409)
  have v4433 := appRule.{16,3,10,_} app3_10 v4430 v4431 v4432 v4414
  have v4435 := piRule.{16,2,9,_} pi2_9 v4414 (liftInput.{16,10,2,_} v4433 v4414)
  have v4438 := appRule.{16,3,10,_} app3_10 v4430 (l0_9.use (opened.{16,3,_} v4430)) (l8_1_0.use (opened.{16,3,_} v4409)) v4414
  have v4440 := piRule.{16,2,9,_} pi2_9 v4414 (liftInput.{16,10,2,_} v4438 v4414)
  have v4441 := localInput.{16,3,_} v4430
  have v4442 := l0_2.use (opened.{16,3,_} v4430)
  have v4445 := appRule.{16,3,10,_} app3_10 v4442 (l0_9.use (opened.{16,3,_} v4442)) (l8_1_0.use (opened.{16,3,_} v4430)) v4441
  have v4447 := piRule.{16,2,9,_} pi2_9 v4441 (liftInput.{16,10,2,_} v4445 v4441)
  have v4449 := appRule.{16,3,9,_} app3_9 v4430 v4447 (l8_1_1.use (opened.{16,3,_} v4409)) v4414
  have v4450 := bindRule.{16,3,9,_} lam3_9 v4409 v4440 v4449
  have v4451 := appRule.{16,3,9,_} app3_9 v4409 v4435 v4450 v4422
  have v4452 := adapt.{16,9,_} v4451 (opened.{16,9,_} v4164)
  have v4453 := adapt.{16,3,_} v4422 (opened.{16,1,_} v4186)
  have v4455 := adapt.{16,3,_} v4422 (opened.{16,1,_} v1326)
  have v4456 := piRule.{16,1,2,_} pi1_2 v1326 v4455
  have v4457 := l0_1.use (opened.{16,2,_} v4412)
  have v4458 := l0_1.use (opened.{16,2,_} v4457)
  have v4460 := localInput.{16,2,_} v4412
  have v4463 := appRule.{16,2,2,_} app2_2 v4458 (l0_1.use (opened.{16,2,_} v4458)) (liftInput.{16,2,2,_} v4460 v4457) (localInput.{16,2,_} v4457)
  have v4464 := adapt.{16,3,_} v4412 (opened.{16,2,_} v4412)
  have v4466 := adapt.{16,3,_} v4420 (opened.{16,2,_} v4412)
  have v4467 := appRule.{16,2,3,_} app2_3 v4464 (l0_2.use (opened.{16,2,_} v4464)) v4466 v4460
  have v4469 := liftInput.{16,3,1,_} (liftInput.{16,3,2,_} v4467 v4457) v4463
  have v4470 := piRule.{16,1,2,_} pi1_2 v4463 v4469
  have v4471 := piRule.{16,2,2,_} pi2_2 v4457 v4470
  have v4472 := liftInput.{16,3,2,_} v4414 v4416
  have v4473 := liftInput.{16,3,2,_} v4472 v4472
  have v4475 := localInput.{16,2,_} v4416
  have v4478 := appRule.{16,2,2,_} app2_2 v4473 (l0_1.use (opened.{16,2,_} v4473)) (liftInput.{16,2,2,_} v4475 v4472) (localInput.{16,2,_} v4472)
  have v4479 := liftInput.{16,3,2,_} v4416 v4416
  have v4482 := piRule.{16,2,2,_} pi2_2 v4441 (l0_1.use (opened.{16,2,_} v4441))
  have v4484 := piRule.{16,2,3,_} pi2_3 v4482 (l0_2.use (opened.{16,2,_} v4482))
  have v4485 := l1_0_10.use (opened.{16,3,_} v4409)
  have v4486 := appRule.{16,3,3,_} app3_3 v4430 v4484 v4485 v4414
  have v4488 := appRule.{16,2,3,_} app2_3 v4479 (l0_2.use (opened.{16,2,_} v4479)) (liftInput.{16,3,2,_} v4486 v4416) v4475
  have v4490 := liftInput.{16,3,1,_} (liftInput.{16,3,2,_} v4488 v4472) v4478
  have v4491 := piRule.{16,1,2,_} pi1_2 v4478 v4490
  have v4492 := piRule.{16,2,2,_} pi2_2 v4472 v4491
  have v4493 := piRule.{16,2,2,_} pi2_2 v4416 v4492
  have v4495 := appRule.{16,3,2,_} app3_2 v4409 v4493 (l1_0_11.use bare) v1244
  have v4496 := appRule.{16,2,2,_} app2_2 v4412 v4471 v4495 v4421
  have v4497 := appRule.{16,2,2,_} app2_2 v1244 v4456 v4496 v1101
  have v4498 := adapt.{16,2,_} v4497 (opened.{16,9,_} v4164)
  have v4499 := appRule.{16,1,2,_} app1_2 v4186 v4453 v4498 v4202
  have v4500 := appRule.{16,2,9,_} app2_9 v4428 v4429 v4452 v4499
  have v4501 := bindRule.{16,9,9,_} lam9_9 v4164 v4424 v4500
  have v4502 := appRule.{16,9,10,_} app9_10 v4425 (l0_49.use (opened.{16,9,_} v4425)) v4427 v4501
  have v4503 := adapt.{16,10,_} v4423 (opened.{16,9,_} v4155)
  have v4504 := piRule.{16,9,9,_} pi9_9 v4155 v4503
  have v4506 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4504
  have v4507 := adapt.{16,3,_} v4422 (opened.{16,9,_} v4155)
  have v4508 := adapt.{16,10,_} v4423 (opened.{16,2,_} v4507)
  have v4509 := adapt.{16,9,_} v4451 (opened.{16,9,_} v4155)
  have v4510 := l0_16.use (opened.{16,9,_} v4155)
  have v4511 := adapt.{16,3,_} v4422 (opened.{16,1,_} v4510)
  have v4512 := appRule.{16,2,2,_} app2_2 v1244 v4456 v4496 v3087
  have v4513 := adapt.{16,2,_} v4512 (opened.{16,9,_} v4155)
  have v4514 := adapt.{16,10,_} v4155 (opened.{16,9,_} v4155)
  have v4516 := appRule.{16,2,9,_} app2_9 v1244 v4193 v4198 v3087
  have v4517 := adapt.{16,9,_} v4516 (opened.{16,9,_} v4155)
  have v4519 := appRule.{16,9,1,_} app9_1 v4514 (l0_16.use (opened.{16,9,_} v4514)) v4517 (localInput.{16,9,_} v4155)
  have v4520 := appRule.{16,1,2,_} app1_2 v4510 v4511 v4513 v4519
  have v4521 := appRule.{16,2,9,_} app2_9 v4507 v4508 v4509 v4520
  have v4522 := bindRule.{16,9,9,_} lam9_9 v4155 v4503 v4521
  have v4523 := appRule.{16,9,10,_} app9_10 v4504 (l0_49.use (opened.{16,9,_} v4504)) v4506 v4522
  have v4524 := adapt.{16,10,_} v4423 (opened.{16,9,_} v4173)
  have v4525 := piRule.{16,9,9,_} pi9_9 v4173 v4524
  have v4527 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4525
  have v4528 := adapt.{16,3,_} v4422 (opened.{16,9,_} v4173)
  have v4529 := adapt.{16,10,_} v4423 (opened.{16,2,_} v4528)
  have v4530 := adapt.{16,9,_} v4451 (opened.{16,9,_} v4173)
  have v4531 := adapt.{16,3,_} v4422 (opened.{16,1,_} v4329)
  have v4532 := appRule.{16,2,2,_} app2_2 v1244 v4456 v4496 v1987
  have v4533 := adapt.{16,2,_} v4532 (opened.{16,9,_} v4173)
  have v4534 := appRule.{16,1,2,_} app1_2 v4329 v4531 v4533 v4337
  have v4535 := appRule.{16,2,9,_} app2_9 v4528 v4529 v4530 v4534
  have v4536 := bindRule.{16,9,9,_} lam9_9 v4173 v4524 v4535
  have v4537 := appRule.{16,9,10,_} app9_10 v4525 (l0_49.use (opened.{16,9,_} v4525)) v4527 v4536
  have v4538 := appRule.{16,2,10,_} app2_10 v1244 v4131 v1246 v3117
  have v4539 := adapt.{16,10,_} v4423 (opened.{16,9,_} v4538)
  have v4540 := piRule.{16,9,9,_} pi9_9 v4538 v4539
  have v4542 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4540
  have v4543 := adapt.{16,3,_} v4422 (opened.{16,9,_} v4538)
  have v4544 := adapt.{16,10,_} v4423 (opened.{16,2,_} v4543)
  have v4545 := adapt.{16,9,_} v4451 (opened.{16,9,_} v4538)
  have v4546 := l0_17.use (opened.{16,9,_} v4538)
  have v4547 := adapt.{16,3,_} v4422 (opened.{16,1,_} v4546)
  have v4548 := appRule.{16,2,2,_} app2_2 v1244 v4456 v4496 v3117
  have v4549 := adapt.{16,2,_} v4548 (opened.{16,9,_} v4538)
  have v4550 := adapt.{16,10,_} v4538 (opened.{16,9,_} v4538)
  have v4552 := appRule.{16,2,9,_} app2_9 v1244 v4193 v4198 v3117
  have v4553 := adapt.{16,9,_} v4552 (opened.{16,9,_} v4538)
  have v4555 := appRule.{16,9,1,_} app9_1 v4550 (l0_17.use (opened.{16,9,_} v4550)) v4553 (localInput.{16,9,_} v4538)
  have v4556 := appRule.{16,1,2,_} app1_2 v4546 v4547 v4549 v4555
  have v4557 := appRule.{16,2,9,_} app2_9 v4543 v4544 v4545 v4556
  have v4558 := bindRule.{16,9,9,_} lam9_9 v4538 v4539 v4557
  have v4559 := appRule.{16,9,10,_} app9_10 v4540 (l0_49.use (opened.{16,9,_} v4540)) v4542 v4558
  have v4560 := adapt.{16,10,_} v4423 (opened.{16,9,_} v4132)
  have v4561 := piRule.{16,9,9,_} pi9_9 v4132 v4560
  have v4563 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4561
  have v4564 := adapt.{16,3,_} v4422 (opened.{16,9,_} v4132)
  have v4565 := adapt.{16,10,_} v4423 (opened.{16,2,_} v4564)
  have v4566 := adapt.{16,9,_} v4451 (opened.{16,9,_} v4132)
  have v4567 := l0_18.use (opened.{16,9,_} v4132)
  have v4568 := adapt.{16,3,_} v4422 (opened.{16,1,_} v4567)
  have v4569 := appRule.{16,2,2,_} app2_2 v1244 v4456 v4496 v3102
  have v4570 := adapt.{16,2,_} v4569 (opened.{16,9,_} v4132)
  have v4571 := adapt.{16,10,_} v4132 (opened.{16,9,_} v4132)
  have v4573 := appRule.{16,2,9,_} app2_9 v1244 v4193 v4198 v3102
  have v4574 := adapt.{16,9,_} v4573 (opened.{16,9,_} v4132)
  have v4576 := appRule.{16,9,1,_} app9_1 v4571 (l0_18.use (opened.{16,9,_} v4571)) v4574 (localInput.{16,9,_} v4132)
  have v4577 := appRule.{16,1,2,_} app1_2 v4567 v4568 v4570 v4576
  have v4578 := appRule.{16,2,9,_} app2_9 v4564 v4565 v4566 v4577
  have v4579 := bindRule.{16,9,9,_} lam9_9 v4132 v4560 v4578
  have v4580 := appRule.{16,9,10,_} app9_10 v4561 (l0_49.use (opened.{16,9,_} v4561)) v4563 v4579
  have v4581 := appRule.{16,2,10,_} app2_10 v1244 v4131 v1246 v4129
  have v4582 := adapt.{16,10,_} v4423 (opened.{16,9,_} v4581)
  have v4583 := piRule.{16,9,9,_} pi9_9 v4581 v4582
  have v4585 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4583
  have v4586 := adapt.{16,3,_} v4422 (opened.{16,9,_} v4581)
  have v4587 := adapt.{16,10,_} v4423 (opened.{16,2,_} v4586)
  have v4588 := adapt.{16,9,_} v4451 (opened.{16,9,_} v4581)
  have v4589 := l0_19.use (opened.{16,9,_} v4581)
  have v4590 := adapt.{16,3,_} v4422 (opened.{16,1,_} v4589)
  have v4591 := appRule.{16,2,2,_} app2_2 v1244 v4456 v4496 v4129
  have v4592 := adapt.{16,2,_} v4591 (opened.{16,9,_} v4581)
  have v4593 := adapt.{16,10,_} v4581 (opened.{16,9,_} v4581)
  have v4595 := appRule.{16,2,9,_} app2_9 v1244 v4193 v4198 v4129
  have v4596 := adapt.{16,9,_} v4595 (opened.{16,9,_} v4581)
  have v4598 := appRule.{16,9,1,_} app9_1 v4593 (l0_19.use (opened.{16,9,_} v4593)) v4596 (localInput.{16,9,_} v4581)
  have v4599 := appRule.{16,1,2,_} app1_2 v4589 v4590 v4592 v4598
  have v4600 := appRule.{16,2,9,_} app2_9 v4586 v4587 v4588 v4599
  have v4601 := bindRule.{16,9,9,_} lam9_9 v4581 v4582 v4600
  have v4602 := appRule.{16,9,10,_} app9_10 v4583 (l0_49.use (opened.{16,9,_} v4583)) v4585 v4601
  have v4603 := l0_49.use (opened.{16,9,_} v4423)
  have v4604 := appRule.{16,10,10,_} app10_10 v337 v3054 v3055 v4423
  have v4605 := adapt.{16,10,_} v4423 (opened.{16,2,_} v4422)
  have v4606 := adapt.{16,3,_} v4422 (opened.{16,1,_} v3102)
  have v4607 := appRule.{16,1,2,_} app1_2 v3102 v4606 v4569 v4152
  have v4608 := appRule.{16,2,9,_} app2_9 v4422 v4605 v4451 v4607
  have v4609 := appRule.{16,9,10,_} app9_10 v4423 v4603 v4604 v4608
  have v4610 := adapt.{16,3,_} v4422 (opened.{16,1,_} v3087)
  have v4611 := appRule.{16,1,2,_} app1_2 v3087 v4610 v4512 v21
  have v4612 := appRule.{16,2,9,_} app2_9 v4422 v4605 v4451 v4611
  have v4613 := appRule.{16,9,10,_} app9_10 v4423 v4603 v4604 v4612
  have v4614 := appRule.{16,1,2,_} app1_2 v3087 v4610 v4512 v22
  have v4615 := appRule.{16,2,9,_} app2_9 v4422 v4605 v4451 v4614
  have v4616 := appRule.{16,9,10,_} app9_10 v4423 v4603 v4604 v4615
  have v4617 := adapt.{16,3,_} v4422 (opened.{16,1,_} v1987)
  have v4618 := appRule.{16,1,2,_} app1_2 v1987 v4617 v4532 v19
  have v4619 := appRule.{16,2,9,_} app2_9 v4422 v4605 v4451 v4618
  have v4620 := appRule.{16,9,10,_} app9_10 v4423 v4603 v4604 v4619
  have v4621 := appRule.{16,1,2,_} app1_2 v1987 v4617 v4532 v20
  have v4622 := appRule.{16,2,9,_} app2_9 v4422 v4605 v4451 v4621
  have v4623 := appRule.{16,9,10,_} app9_10 v4423 v4603 v4604 v4622
  have v4624 := adapt.{16,3,_} v4422 (opened.{16,1,_} v1101)
  have v4625 := appRule.{16,1,2,_} app1_2 v1101 v4624 v4497 v0
  have v4626 := appRule.{16,2,9,_} app2_9 v4422 v4605 v4451 v4625
  have v4627 := appRule.{16,9,10,_} app9_10 v4423 v4603 v4604 v4626
  have v4628 := appRule.{16,1,2,_} app1_2 v1101 v4624 v4497 v1
  have v4629 := appRule.{16,2,9,_} app2_9 v4422 v4605 v4451 v4628
  have v4630 := appRule.{16,9,10,_} app9_10 v4423 v4603 v4604 v4629
  exact give (high (Live.up (mark.{16,10,_} 1 v3104) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 1 v4130) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 1 v1247) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 1 v1988) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 1 v3089) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 1 v3119) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 8 v4154) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 8 v4161) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 8 v4163) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 8 v4170) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 8 v4172) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 8 v4179) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 8 v4181) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 10 v4206) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 10 v4211) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4234) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4242) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4250) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4258) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4266) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4274) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4282) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4290) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 14 v4314) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 13 v4321) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 11 v4354) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 12 v4408) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 17 v4502) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 17 v4523) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 17 v4537) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 17 v4559) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 17 v4580) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 17 v4602) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 16 v4609) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 16 v4613) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 16 v4616) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 16 v4620) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 16 v4623) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 16 v4627) (by decide))) <|
    give (high (Live.up (mark.{16,10,_} 16 v4630) (by decide))) <|
    done

end Chart

end
end ReturnLaw.Clock
